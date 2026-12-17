/*
 * cc2.python.c -- Python generator for Portable C Compiler.
 *
 * Input:  intermediate text produced by cc0 (lines: ! ^ " % # $).
 * Output: Python source on stdout.
 *
 * Build: make python-backend
 * Verify: python verify.py
 *
 * Модель целых (см. README):
 *   - регистр (ALU)      : знаковый = Python bigint, беззнаковый = 150 бит;
 *   - память             : сырые байты; заворот только при записи в целевой тип
 *                          (или при явном приведении к нему).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include "../arch/python/macdefs.h"   /* SZINT, SZUNSIGNED, ... -- тот же ABI, что во фронтенде */

#define MAXLINE 8192
#define MAXNODE 262144

/* базовые типы pcc */
enum { T_VOID = 0, T_BOOL = 1, T_CHAR, T_UCHAR, T_SHORT, T_USHORT,
       T_INT, T_UNSIGNED, T_LONG, T_ULONG, T_LONGLONG, T_ULONGLONG,
       T_FLOAT, T_DOUBLE, T_LDOUBLE };

typedef struct Node {
	int op, ty;
	int fpswap;         /* ATTR_FP_SWAPPED: фронтенд обратил сравнение (NaN!) */
	int ssz;            /* ATTR_P2STRUCT: размер структуры в байтах */
	int sslot;          /* STCALL: слот кадра fb-sslot под копию результата */
	long long val, rval;
	char name[256];
	struct Node *l, *r;
} Node;

typedef struct Item {
	int kind;           /* 0=statement(node), 1=label */
	int label;
	Node *n;
} Item;

static char **lines;
static int nlines, caplines;
static Node pool[MAXNODE];
static int npool;
static Item items[MAXNODE];
static int nitems;

/* параметры текущей функции: смещения от fb (положительные), ширины, типы */
static int poff[64], pw[64], pty[64], np;
#define PTY_STRUCT (-1)     /* структура по значению: в кадре, pw -- размер */
/* "$ @starg <функция> <смещение> <размер>" от cc0 (arch/python/code.c) */
static int saoff[64], sasz[64], nsa;
static int has_vararg, va_off;
static int paoff[64], paty[64], npa;
#define MAXLADDR 8192
static long long laoff[MAXLADDR];
static int lasz[MAXLADDR], nla;

/* TEMP, у которого берут адрес (ADDROF, op 58; появляется с cc0 -xtemps):
 * живёт не в переменной Python, а в слоте кадра ниже локалов, по адресу fb-off.
 * Остальные TEMP -- обычные локальные переменные Python (tN). */
#define MAXMT 256
static long long mtnum[MAXMT];
static int mtoff[MAXMT], mtty[MAXMT], nmt;

static int memtemp(Node *n)
{
	int i;
	if (!n || n->op != 8)
		return -1;
	for (i = 0; i < nmt; i++)
		if (mtnum[i] == n->rval)
			return i;
	return -1;
}

static int is_leaf(int op)
{
	switch (op) {
	case 2: case 6: case 7: case 8: case 4: case 5: case 47:
		return 1;
	}
	return 0;
}
static int is_binary(int op)
{
	if (op >= 10 && op <= 19) return 1;     /* 20 COMPL -- унарный */
	switch (op) {
	case 25: case 26: case 27: case 28: case 29: case 30:
	case 31: case 32: case 33: case 34: case 35: case 48:
	case 49: case 50: case 55: case 41: case 43:
	case 45: case 53: case 39: case 40:
		return 1;
	}
	return 0;
}
static int is_compare(int op)
{
	return op >= 25 && op <= 34;
}
static const char *opname(int op)
{
	switch (op) {
	case 10: return "+";
	case 11: return "-";
	case 12: return "/";
	case 13: return "%";
	case 14: return "*";
	case 15: return "&";
	case 16: return "|";
	case 17: return "^";
	case 18: return "<<";
	case 19: return ">>";
	case 25: return "==";
	case 26: return "!=";
	case 27: return "<=";
	case 28: return "<";
	case 29: return ">=";
	case 30: return ">";
	case 31: return "<=";   /* ULE */
	case 32: return "<";    /* ULT */
	case 33: return ">=";   /* UGE */
	case 34: return ">";    /* UGT */
	}
	return "?";
}

/* --- модель типов --- */

static int tybase(int ty) { return ty & 0x1f; }
static int is_pointer(int ty) { return (ty & 0x60) == 0x20; }

static int is_unsigned(int ty)
{
	switch (tybase(ty)) {
	case T_UCHAR: case T_USHORT: case T_UNSIGNED:
	case T_ULONG: case T_ULONGLONG:
		return 1;
	}
	return 0;
}

/* размер в памяти, бит (кратен 8; тот же, что выделяет фронтенд) */
static int tystore(int ty)
{
	static const int b[16] = { 0, SZBOOL, SZCHAR, SZCHAR, SZSHORT, SZSHORT,
		SZINT, SZINT, SZLONG, SZLONG, SZLONGLONG, SZLONGLONG,
		SZFLOAT, SZDOUBLE, SZLDOUBLE };
	int base = tybase(ty);
	return (base >= 0 && base < 16) ? b[base] : 0;
}
static int tybytes(int ty)
{
	return (tystore(ty) + 7) / 8;
}

/* семантическая ширина, бит: до неё приводится значение; 0 = не целое */
static int tybits(int ty)
{
	return tystore(ty);
}

static int is_float(int ty)
{
	int base = tybase(ty);
	return !is_pointer(ty) && (base == T_FLOAT || base == T_DOUBLE ||
	    base == T_LDOUBLE);
}
static int is_f32(int ty) { return !is_pointer(ty) && tybase(ty) == T_FLOAT; }

static void pads(int indent)
{
	int i;
	for (i = 0; i < indent; i++) putchar(' ');
}

static int curline2;
static Node *parse_node(void)
{
	char *p, *save;
	int op, ty, k;
	Node *n;
	if (curline2 >= nlines || strncmp(lines[curline2], "\" ", 2) != 0)
		return NULL;
	p = lines[curline2++] + 2;
	op = strtol(p, &save, 10); p = save;
	ty = strtol(p, &save, 10); p = save;
	strtol(p, &save, 10); p = save;         /* qual */
	if (npool >= MAXNODE) { fprintf(stderr, "cc2.python: node pool full\n"); exit(1); }
	n = &pool[npool++];
	memset(n, 0, sizeof(*n));
	n->op = op; n->ty = ty;
	/* атрибуты узла: " + атип размер арг... ". ATTR_FP_SWAPPED (1) с
	 * аргументом 1 -- andorbr обратил сравнение (LT -> GE для ветки "иначе");
	 * для float это неверно на NaN, emit_expr пишет not (исходное). */
	{
		/* атрибуты подряд: атип размер арг1..аргN атип размер ... */
		char *a = strstr(p, " + ");
		if (a) {
			a += 3;
			for (;;) {
				long at, sz, i, a0 = 0;
				at = strtol(a, &save, 10);
				if (save == a) break;
				a = save;
				sz = strtol(a, &save, 10);
				if (save == a) break;
				a = save;
				for (i = 0; i < sz; i++) {
					long v = strtol(a, &save, 10);
					if (i == 0) a0 = v;
					a = save;
				}
				if (at == 1 && a0 == 1)
					n->fpswap = 1;
				if (at == 7)            /* ATTR_P2STRUCT: размер, выравнивание */
					n->ssz = (int)a0;
			}
		}
	}
	if (is_leaf(op)) {
		while (*p == ' ') p++;
		if (isdigit((unsigned char)*p) || *p == '-') {
			n->val = strtoll(p, &save, 10); p = save;
			/* REG/OREG/TEMP печатают ещё и номер */
			if (op == 6 || op == 7 || op == 8) {
				while (*p == ' ') p++;
				n->rval = strtoll(p, &save, 10); p = save;
			}
		} else {
			k = 0;
			while (*p && *p != ' ' && *p != '\r' && *p != '\n' && k < 255)
				n->name[k++] = *p++;
			n->name[k] = 0;
		}
	} else if (op != 2 && op != 4) {
		while (*p == ' ') p++;
		n->rval = strtoll(p, &save, 10); p = save;
	}
	if (op == 2 || op == 4 || op == 53 || op == 9) {
		while (*p == ' ') p++;
		k = 0;
		while (*p && *p != ' ' && *p != '\r' && *p != '\n' && k < 255)
			n->name[k++] = *p++;
		n->name[k] = 0;
		/* "+ ..." -- это список атрибутов узла (n_ap), а не имя */
		if (strcmp(n->name, "+") == 0)
			n->name[0] = 0;
		if (op == 4 && !n->val && n->name[0] &&
		    (isdigit((unsigned char)n->name[0]) || n->name[0] == '-')) {
			n->val = strtoll(n->name, NULL, 10);
		}
	}
	if (!is_leaf(op)) n->l = parse_node();
	if (is_binary(op)) n->r = parse_node();
	return n;
}

/* MINUS(REG r5, ICON off) -- локальная переменная на смещении off от кадра */
static int slotoff(Node *n, long long *off)
{
	if (!n || n->op != 23) return 0;
	n = n->l;
	if (!n || n->op != 11) return 0;
	if (!n->l || n->l->op != 6 || n->l->rval != 5) return 0;  /* r5 = frame */
	if (!n->r || n->r->op != 4) return 0;
	*off = n->r->val;
	return 1;
}

/* DECREF типа: снять один уровень указателя */
static int deref_ty(int ty)
{
	return ((ty >> 2) & ~0x1f) | (ty & 0x1f);
}

static void emit_expr(Node *n, int ty);
static int qnum;         /* имена qaN/qbN для деления без tdiv/tmod */
static int inrange(Node *r, int ty);
static void emit_wrapped(Node *rhs, int ty);
static int objbytes(int ty);

/* --- статические данные: объекты в низу HEAP ---
 *
 * IR печатает статику как ассемблерные строки:
 *   _gv: / L251:                  -- метка объекта
 *   *  <value>                    -- значение (ширина -- по типу из кода)
 *   * \t.word 100 / \t.long L251    -- значение с директивой / адрес метки
 *   .byte 141,142,0               -- байты (восьмеричные!)
 *   .comm _buf,04                 -- неинициализированный, размер в восьмеричной
 *   @f 1.5f / @d 2.25 / @x ...     -- float-константы (см. ninval)
 * Код обращается к объекту через NAME (значение по адресу) и ICON с именем
 * (сам адрес). Адреса -- индексы в HEAP, статика растёт от 8 вверх.
 */
#define MAXSTAT 8192
struct statobj {
	char name[64];
	long long addr;
	long long size;
	long long off;          /* текущее смещение при измерении */
};
static struct statobj sobj[MAXSTAT];
static int nsobj;

/* Скалярная статика без взятого адреса живёт в глобальной переменной
 * Питона G<имя>, а не в HEAP: чтение -- LOAD_GLOBAL вместо индекса во
 * вьюхе. Условия: к имени обращаются только как NAME со смещением 0 и
 * одним типом; нет ICON с этим именем (адрес) ни в коде, ни в данных.
 * Начальное значение берётся из HEAP после инициализации статики. */
static int noglobals, gp_off;    /* acc[].gty: 0 -- нет NAME, >0 -- тип+1, -1 -- нельзя */
static long long static_end;

/* определённые в IR функции: их аргументы -- пары (смещение, значение);
 * всё прочее -- внешние (libc), им аргументы передаются как значения */
#define MAXFN 4096
static char deffn[MAXFN][64];
static int ndeffn;

static int is_defined_fn(const char *name)
{
	int i;
	for (i = 0; i < ndeffn; i++)
		if (strcmp(deffn[i], name) == 0)
			return 1;
	return 0;
}

/* Указатель на функцию -- номер в общей таблице _FTAB (0 = NULL):
 * свои функции -- 1..ndeffn в порядке определения, внешние (libc), у
 * которых взяли адрес, -- дальше по мере появления. Вызов через
 * указатель -- _FTAB[p](...). */
#define MAXEXTFN 1024
static char extfn[MAXEXTFN][64];
static int nextfn;

static int fn_id(const char *name)
{
	int i;
	for (i = 0; i < ndeffn; i++)
		if (strcmp(deffn[i], name) == 0)
			return i + 1;
	for (i = 0; i < nextfn; i++)
		if (strcmp(extfn[i], name) == 0)
			return ndeffn + i + 1;
	if (nextfn >= MAXEXTFN || strlen(name) >= sizeof extfn[0]) {
		fprintf(stderr, "cc2.python: too many function pointers\n");
		exit(1);
	}
	snprintf(extfn[nextfn], sizeof extfn[0], "%s", name);
	nextfn++;
	return ndeffn + nextfn;
}

/* параметры main: нужны точке входа для argc/argv */
static int main_pn;
static int main_poff[8];

/* имя -> номер статики: открытая адресация (было: перебор всех статик со
 * strcmp -- квадрат по их числу; при самосборке strcmp -- цикл на Питоне) */
#define STATHASH 32768          /* степень двойки, >= 4 * MAXSTAT */
static int stat_hidx[STATHASH];  /* номер статики + 1; 0 -- пусто */

static unsigned stat_hash(const char *s)
{
	unsigned h = 2166136261u;
	while (*s)
		h = (h ^ (unsigned char)*s++) * 16777619u;
	return h;
}

static int stat_find(const char *name)
{
	unsigned h = stat_hash(name) & (STATHASH - 1);
	while (stat_hidx[h]) {
		if (strcmp(sobj[stat_hidx[h] - 1].name, name) == 0)
			return stat_hidx[h] - 1;
		h = (h + 1) & (STATHASH - 1);
	}
	return -1;
}

static int stat_get(const char *name)
{
	int i = stat_find(name);
	if (i >= 0)
		return i;
	if (nsobj >= MAXSTAT ||
	    strlen(name) >= sizeof sobj[0].name)
		return -1;
	snprintf(sobj[nsobj].name, sizeof sobj[0].name, "%s", name);
	sobj[nsobj].size = 0;
	sobj[nsobj].off = 0;
	{
		unsigned h = stat_hash(name) & (STATHASH - 1);
		while (stat_hidx[h])
			h = (h + 1) & (STATHASH - 1);
		stat_hidx[h] = nsobj + 1;
	}
	nsobj++;
	return nsobj - 1;
}

/* адрес статического объекта; -1 -- нет такого */
static long long static_addr(const char *name)
{
	int i = stat_find(name);
	return i < 0 ? -1 : sobj[i].addr;
}

/* ширина директивы данных в байтах (имена -- из astypnames pcc) */
static int dirwidth(const char *dir)
{
	if (strcmp(dir, ".byte") == 0) return SZCHAR / 8;
	if (strcmp(dir, ".short") == 0) return SZSHORT / 8;
	if (strcmp(dir, ".word") == 0) return SZINT / 8;
	if (strcmp(dir, ".long") == 0) return SZLONG / 8;
	if (strcmp(dir, ".quad") == 0) return SZLONGLONG / 8;
	if (dir[0] == 0) return SZINT / 8;
	return 0;
}

/* тип доступа к имени из кода: NAME -- объект, ICON -- адрес */
#define MAXACC 8192
static struct { char name[64]; int w, gty; } acc[MAXACC];
static int nacc;

/* имя -> первая встреченная ширина доступа; хеш как у статики */
#define ACCHASH 32768           /* степень двойки, >= 4 * MAXACC */
static int acc_hidx[ACCHASH];   /* номер в acc[] + 1; 0 -- пусто */

static int acc_find(const char *name)
{
	unsigned h = stat_hash(name) & (ACCHASH - 1);
	while (acc_hidx[h]) {
		if (strcmp(acc[acc_hidx[h] - 1].name, name) == 0)
			return acc_hidx[h] - 1;
		h = (h + 1) & (ACCHASH - 1);
	}
	return -1;
}

static int acc_width(const char *name)
{
	int i = acc_find(name);
	return i >= 0 && acc[i].w >= 0 ? acc[i].w : 4;  /* разумное умолчание */
}

/* разобранная строка данных */
enum { D_NONE, D_LABEL, D_COMM, D_BYTE, D_WORD, D_FLTF, D_FLTX, D_SKIP };
struct dline {
	int kind;
	char name[64];
	long long val;
	int width;
	char sym[64];
	char rest[128];
	int ftype;
	unsigned w0, w1;
};

static int is_label_line(const char *ln)
{
	const char *c;
	if (!isalpha((unsigned char)ln[0]) && ln[0] != '_')
		return 0;
	c = strchr(ln, ':');
	if (!c)
		return 0;
	for (c++; *c; c++)
		if (*c != '\n' && *c != '\r')
			return 0;
	return 1;
}

/* распознать строку данных IR; возвращает 0, если это не данные */
static int parse_data(const char *ln, struct dline *d)
{
	char dir[32] = "", tok[128];
	const char *p;
	int i;

	d->kind = D_NONE;
	d->sym[0] = 0;
	d->width = 0;
	if ((isalpha((unsigned char)ln[0]) || ln[0] == '_') && strchr(ln, ':')) {
		/* метка, возможно с содержимым в той же строке: "_sv:/t.=.+4" */
		const char *c = strchr(ln, ':');
		const char *p2 = c + 1;
		i = (int)(c - ln);
		if (i >= (int)sizeof d->name) i = sizeof d->name - 1;
		memcpy(d->name, ln, i);
		d->name[i] = 0;
		while (*p2 == ' ' || *p2 == '\t') p2++;
		if (*p2 && *p2 != '\r' && *p2 != '\n' &&
		    sscanf(p2, ".=.+%lld", &d->val) == 1) {
			d->kind = D_SKIP;       /* зарезервировать место, данных нет */
			return 1;
		}
		if (strncmp(p2, ".byte ", 6) == 0) {
			snprintf(d->rest, sizeof d->rest, "%s", p2 + 6);
			d->kind = D_BYTE;
			return 1;
		}
		d->kind = D_LABEL;
		return 1;
	}
	if (strncmp(ln, ".comm ", 6) == 0) {
		char nm[64];
		unsigned long sz;
		if (sscanf(ln + 6, "%63[^,],%lo", nm, &sz) == 2) {
			snprintf(d->name, sizeof d->name, "%s", nm);
			d->val = (long long)sz;
			d->kind = D_COMM;
			return 1;
		}
		return 0;
	}
	if (strncmp(ln, ".byte ", 6) == 0) {
		snprintf(d->rest, sizeof d->rest, "%s", ln + 6);
		d->kind = D_BYTE;
		return 1;
	}
	if (ln[0] == '@') {
		p = ln + 2;
		while (*p == ' ') p++;
		if (ln[1] == 'x') {
			sscanf(p, "%d %x %x", &d->ftype, &d->w0, &d->w1);
			d->kind = D_FLTX;
			return 1;
		}
		if (ln[1] == 'f' || ln[1] == 'd') {
			snprintf(d->rest, sizeof d->rest, "%s", p);
			/* хвост строки: убрать пробелы и перевод строки */
			for (i = (int)strlen(d->rest) - 1; i >= 0 &&
			    (d->rest[i] == ' ' || d->rest[i] == '\t' ||
			     d->rest[i] == '\r' || d->rest[i] == '\n'); i--)
				d->rest[i] = 0;
			d->kind = D_FLTF;
			d->name[0] = ln[1];      /* 'f' или 'd' */
			return 1;
		}
		return 0;
	}
	if (ln[0] != '*')
		return 0;
	p = ln + 1;
	while (*p == ' ' || *p == '\t') p++;
	if (strncmp(p, ".=.+", 4) == 0) {
		d->name[0] = 0;
		d->val = strtoll(p + 4, NULL, 10);
		d->kind = D_SKIP;
		return 1;
	}
	if (*p == '.') {                        /* директива */
		i = 0;
		while (*p && *p != ' ' && *p != '\t' && i < (int)sizeof dir - 1)
			dir[i++] = *p++;
		dir[i] = 0;
		while (*p == ' ' || *p == '\t') p++;
	}
	i = 0;
	while (*p && *p != ' ' && *p != '\t' && *p != '\n' && *p != '\r' &&
	    i < (int)sizeof tok - 1)
		tok[i++] = *p++;
	tok[i] = 0;
	if (tok[0] == 0)
		return 0;
	d->width = dirwidth(dir);
	d->kind = D_WORD;
	if (isdigit((unsigned char)tok[0]) || tok[0] == '-')
		d->val = strtoll(tok, NULL, 10);
	else {
		char *pm = strchr(tok, '+');
		if (!pm) pm = strchr(tok, '-');
		if (pm) {
			d->val = strtoll(pm, NULL, 10);
			*pm = 0;
		} else {
			d->val = 0;
		}
		snprintf(d->sym, sizeof d->sym, "%s", tok);
	}
	return 1;
}

/* запомнить ширину доступа к имени из строки кода: NAME -- объект, ICON -- адрес */
static void gp_note(int i, int op, int ty, long long val);

static void note_access(const char *ln)
{
	int op, ty, i;
	long long val;
	char nm[64];
	char *p = (char *)ln + 2, *q;

	/* op тип квалификатор значение имя [ + атрибуты] */
	op = (int)strtol(p, &q, 10);
	if (q == p || (op != 2 && op != 4))
		return;
	p = q;
	ty = (int)strtol(p, &q, 10); p = q;
	strtol(p, &q, 10); p = q;
	val = strtoll(p, &q, 10);
	if (q == p)
		return;
	p = q;
	while (*p == ' ' || *p == '\t')
		p++;
	if (*p == 0 || isdigit((unsigned char)*p) || *p == '-' || *p == '+' ||
	    *p == '\n' || *p == '\r')
		return;
	for (i = 0; i < 63 && p[i] && p[i] != ' ' && p[i] != '\t' &&
	    p[i] != '\n' && p[i] != '\r'; i++)
		nm[i] = p[i];
	nm[i] = 0;
	i = acc_find(nm);
	if (i < 0) {
		if (nacc >= MAXACC) {
			fprintf(stderr, "cc2.python: too many static objects accessed\n");
			exit(1);
		}
		{
			unsigned h = stat_hash(nm) & (ACCHASH - 1);
			snprintf(acc[nacc].name, sizeof acc[0].name, "%s", nm);
			acc[nacc].w = -1;
			acc[nacc].gty = 0;
			while (acc_hidx[h])
				h = (h + 1) & (ACCHASH - 1);
			acc_hidx[h] = nacc + 1;
			i = nacc++;
		}
	}
	/* ширина -- по первому обращению без атрибутов (с ними -- структуры,
	 * их ширина директив данных берётся по умолчанию, как раньше) */
	if (acc[i].w < 0 && !strstr(p, " + "))
		acc[i].w = objbytes(op == 2 ? ty : deref_ty(ty));
	gp_note(i, op, ty, val);
}

/* следующий восьмеричный байт из ".byte 141,142,0"; -1 -- конец */
static long long next_oct(const char **qp)
{
	const char *q = *qp;
	long long v;
	while (*q == ',' || *q == ' ' || *q == '\t')
		q++;
	if (!isdigit((unsigned char)*q)) {
		*qp = q;
		return -1;
	}
	v = strtoll(q, (char **)&q, 8);
	*qp = q;
	return v;
}

/* проход 1: размеры объектов и адреса */
static void measure_statics(void)
{
	struct dline d;
	int i, cur = -1;

	for (i = 0; i < nlines; i++) {
		if (!parse_data(lines[i], &d))
			continue;
		if ((d.kind == D_SKIP || d.kind == D_BYTE) && d.name[0])
			cur = stat_get(d.name);
		switch (d.kind) {
		case D_LABEL:
			cur = stat_get(d.name);
			break;
		case D_COMM:
			cur = stat_get(d.name);
			if (cur >= 0 && d.val > sobj[cur].size)
				sobj[cur].size = d.val;
			break;
		case D_WORD:
			if (d.sym[0]) {         /* адрес имени в данных */
				int ai = acc_find(d.sym);
				if (ai >= 0)
					acc[ai].gty = -1;
			}
			if (cur < 0) break;
			sobj[cur].off += d.width ? d.width :
			    (d.sym[0] ? acc_width(d.sym) : acc_width(sobj[cur].name));
			break;
		case D_BYTE: {
			const char *q = d.rest;
			int nb = 0;
			while (next_oct(&q) >= 0)
				nb++;
			if (cur >= 0) sobj[cur].off += nb;
			break;
		}
		case D_FLTF:
			if (cur >= 0) sobj[cur].off += d.name[0] == 'f' ? 4 : 8;
			break;
		case D_FLTX:
			if (cur >= 0) sobj[cur].off += d.ftype == T_FLOAT ? 4 : 8;
			break;
		case D_SKIP:
			if (cur >= 0) sobj[cur].off += d.val;
			break;
		}
		if (cur >= 0 && sobj[cur].off > sobj[cur].size)
			sobj[cur].size = sobj[cur].off;
	}
	/* адреса: 8, 16-байтное выравнивание, без наложений */
	static_end = 8;
	for (i = 0; i < nsobj; i++) {
		sobj[i].addr = (static_end + 15) & ~15;
		static_end = sobj[i].addr + (sobj[i].size > 0 ? sobj[i].size : 1);
		sobj[i].off = 0;
	}
}

/* проход 2: значения в HEAP (после присвоения адресов) */
static int gpromoted(const char *name)
{
	int i;
	if (noglobals || gp_off)
		return 0;
	i = acc_find(name);
	return i >= 0 && acc[i].gty > 0;
}

static void gp_note(int i, int op, int ty, long long val)
{
	int b;
	if (acc[i].gty < 0)
		return;
	if (op == 4) {                  /* адрес объекта */
		acc[i].gty = -1;
		return;
	}
	b = tybase(ty);
	if (val != 0 ||
	    !(is_pointer(ty) || b == T_DOUBLE || b == T_LDOUBLE ||
	      (tybits(ty) > 0 && tybits(ty) <= 64 && b != T_FLOAT))) {
		acc[i].gty = -1;
		return;
	}
	if (acc[i].gty == 0)
		acc[i].gty = ty + 1;
	else if (acc[i].gty != ty + 1)
		acc[i].gty = -1;
}

/* после measure_statics: только известная статика, не функции */
static void gp_analyze(void)
{
	int i;
	for (i = 0; i < nacc; i++)
		if (acc[i].gty > 0 &&
		    (stat_find(acc[i].name) < 0 || is_defined_fn(acc[i].name)))
			acc[i].gty = -1;
}

/* начальные значения перенесённых в Питон глобалов -- из HEAP */
static void gp_init(void)
{
	int i;
	Node nd;
	for (i = 0; i < nacc; i++) {
		if (noglobals || acc[i].gty <= 0)
			continue;
		memset(&nd, 0, sizeof nd);
		nd.op = 2;
		nd.ty = acc[i].gty - 1;
		snprintf(nd.name, sizeof nd.name, "%s", acc[i].name);
		printf("G%s = ", acc[i].name);
		gp_off = 1;
		emit_expr(&nd, nd.ty);
		gp_off = 0;
		putchar('\n');
	}
}

/* записываемые функцией глобалы: объявление global */
static char gp_wr[MAXACC];
static void gp_scanwr(Node *n)
{
	if (!n)
		return;
	if (n->op == 49 && n->l && n->l->op == 2 && gpromoted(n->l->name))
		gp_wr[acc_find(n->l->name)] = 1;
	gp_scanwr(n->l);
	if (is_binary(n->op))
		gp_scanwr(n->r);
}

static void emit_statics(void)
{
	struct dline d;
	int i, cur = -1;

	for (i = 0; i < nlines; i++) {
		if (!parse_data(lines[i], &d))
			continue;
		if (d.kind == D_LABEL) {
			cur = stat_find(d.name);
			continue;
		}
		if ((d.kind == D_SKIP || d.kind == D_BYTE) && d.name[0])
			cur = stat_find(d.name);
		if (d.kind == D_COMM || cur < 0)
			continue;
		{
			long long a = sobj[cur].addr + sobj[cur].off;
			switch (d.kind) {
			case D_WORD: {
				int w = d.width ? d.width : acc_width(sobj[cur].name);
				if (d.sym[0]) {
					long long t = static_addr(d.sym);
					/* функция (у неё тоже есть метка) или
					 * внешнее имя -- номер в _FTAB */
					if (is_defined_fn(d.sym) || t < 0)
						t = fn_id(d.sym);
					else
						t += d.val;
					printf("_st%d(HEAP, %lld, %lld)\n", w, a, t);
				} else {
					/* отрицательное -- в беззнаковое той же ширины */
					unsigned long long v = (unsigned long long)d.val;
					if (w < 8)
						v &= (1ULL << (8 * w)) - 1;
					printf("_st%d(HEAP, %lld, %llu)\n", w, a, v);
				}
				sobj[cur].off += w;
				break;
			}
			case D_BYTE: {
				const char *q = d.rest;
				long long n = 0, v;
				while (next_oct(&q) >= 0)
					n++;            /* длина среза известна заранее */
				q = d.rest;
				printf("HEAP[%lld:%lld] = bytes([", a, a + n);
				{
					long long k = 0;
					while ((v = next_oct(&q)) >= 0) {
						printf("%s%lld", k ? ", " : "", v);
						k++;
					}
				}
				printf("])\n");
				sobj[cur].off += n;
				break;
			}
			case D_FLTF:
				if (d.name[0] == 'f')
					printf("_stf(HEAP, %lld, f32(_num('%s')))\n",
					    a, d.rest);
				else
					printf("_std(HEAP, %lld, _num('%s'))\n",
					    a, d.rest);
				sobj[cur].off += d.name[0] == 'f' ? 4 : 8;
				break;
			case D_FLTX:
				if (d.ftype == T_FLOAT) {
					printf("_stf(HEAP, %lld, f32(_dec('f', 0x%x, 0x%x)))\n",
					    a, d.w0, d.w1);
					sobj[cur].off += 4;
				} else {
					printf("_std(HEAP, %lld, _dec('d', 0x%x, 0x%x))\n",
					    a, d.w0, d.w1);
					sobj[cur].off += 8;
				}
				break;
			case D_SKIP:
				sobj[cur].off += d.val;
				break;
			}
		}
	}
}

/* --- параметры функции --- */

static int is_framereg(Node *n)
{
	return n && n->op == 6 && n->rval == 5;
}

/* PLUS(REG r5, ICON off) -- адрес параметра */
static int is_slotplus(Node *n, int *off)
{
	if (!n || n->op != 10 || !n->r || n->r->op != 4)
		return 0;
	if (!is_framereg(n->l))
		return 0;
	*off = (int)n->r->val;
	return 1;
}

static void addparam(int off, int w, int ty)
{
	int i, j;
	for (i = 0; i < nsa; i++)
		if (off >= saoff[i] && off < saoff[i] + sasz[i]) {
			if (ty == PTY_STRUCT && off == saoff[i])
				break;          /* сама структура */
			return;                 /* поле структуры-параметра */
		}
	for (i = 0; i < np; i++) {
		if (poff[i] == off) {
			if (w > pw[i]) { pw[i] = w; pty[i] = ty; }
			return;
		}
		if (poff[i] > off)
			break;
	}
	if (np >= 64)
		return;
	for (j = np; j > i; j--) {
		poff[j] = poff[j-1];
		pw[j] = pw[j-1];
		pty[j] = pty[j-1];
	}
	poff[i] = off;
	pw[i] = w;
	pty[i] = ty;
	np++;
}

/* найти TEMP под ADDROF; slot -- первое смещение ниже области локалов */
static void scanmemtemps(Node *n, int base)
{
	int i;
	if (!n)
		return;
	if (n->op == 58 && n->l && n->l->op == 8) {
		for (i = 0; i < nmt; i++)
			if (mtnum[i] == n->l->rval)
				break;
		if (i == nmt && nmt < MAXMT) {
			mtnum[nmt] = n->l->rval;
			mtty[nmt] = n->l->ty;
			mtoff[nmt] = base + 16 * (nmt + 1);
			nmt++;
		}
	}
	scanmemtemps(n->l, base);
	scanmemtemps(n->r, base);
}

/* параметр "в переменной": к слоту fb+off обращаются только чтением
 * своего же типа. Иначе (запись, адрес, другой тип) -- живёт в HEAP. */
static int pbad[64];

static int pidx(int off)
{
	int i;
	for (i = 0; i < np; i++)
		if (poff[i] == off)
			return i;
	return -1;
}

static int ppromoted(int off)
{
	int i = pidx(off);
	return i >= 0 && !pbad[i];
}

static void pmarkbad(int off)
{
	int i = pidx(off);
	if (i >= 0)
		pbad[i] = 1;
}

static void pscan(Node *n)
{
	int off, i;
	if (!n)
		return;
	if (n->op == 49 && n->l && n->l->op == 23 && is_slotplus(n->l->l, &off)) {
		pmarkbad(off);
		pscan(n->r);
		return;
	}
	if (n->op == 23 && is_slotplus(n->l, &off)) {
		i = pidx(off);
		if (i >= 0 && n->ty != pty[i])
			pbad[i] = 1;
		return;
	}
	if (is_slotplus(n, &off)) {
		pmarkbad(off);
		return;
	}
	pscan(n->l);
	pscan(n->r);
}

/* Промоция скалярных локалов (fb - off) без взятого адреса в переменные Python l<off> */
#define MAXLOC 512
static long long loff[MAXLOC];
static int lty[MAXLOC], lsz[MAXLOC], lbad[MAXLOC], nloc;
static long long lbad_addr[MAXLOC];
static int nlbad_addr;

static int is_slotminus(Node *n, long long *off)
{
	if (!n || n->op != 11) return 0;
	if (!n->l || n->l->op != 6 || n->l->rval != 5) return 0;
	if (!n->r || n->r->op != 4 || n->r->name[0]) return 0;
	*off = n->r->val;
	return *off > 0;
}

static int lidx(long long off)
{
	int i;
	for (i = 0; i < nloc; i++)
		if (loff[i] == off) return i;
	return -1;
}

static int lpromoted(long long off)
{
	int i = lidx(off);
	return i >= 0 && !lbad[i];
}

static int is_sou(int ty);
static void lscan(Node *n)
{
	long long off;
	if (!n) return;
	if (n->op == 23 && is_slotminus(n->l, &off)) {
		int ty = n->ty;
		int sz = objbytes(ty);
		int i = lidx(off);
		int bad = (sz <= 0 || sz > 8 || is_sou(ty));
		if (i < 0) {
			if (nloc < MAXLOC) {
				i = nloc++;
				loff[i] = off;
				lty[i] = ty;
				lsz[i] = sz;
				lbad[i] = bad;
			}
		} else {
			if (lty[i] != ty || bad)
				lbad[i] = 1;
		}
		return;
	}
	if (is_slotminus(n, &off)) {
		/* Адрес fb-off взят явно (массив, структура или &x) */
		if (nlbad_addr < MAXLOC)
			lbad_addr[nlbad_addr++] = off;
		return;
	}
	lscan(n->l);
	lscan(n->r);
}

static void lfinalize(void)
{
	int i, j;
	/* Если два слота перекрываются по байтам, оба в память */
	for (i = 0; i < nloc; i++) {
		long long a1 = loff[i] - lsz[i], b1 = loff[i];
		for (j = i + 1; j < nloc; j++) {
			long long a2 = loff[j] - lsz[j], b2 = loff[j];
			if (a1 < b2 && a2 < b1) {
				lbad[i] = 1;
				lbad[j] = 1;
			}
		}
		/* Если фронтенд передал точный размер взятого адреса ($ @laddr),
		 * проверяем только пересечение [a1,b1) с [bad_off - sz, bad_off).
		 * Иначе (IR от cc0) -- консервативное правило off <= bad_off. */
		for (j = 0; j < nlbad_addr; j++) {
			int m, found = 0;
			long long a2 = 0, b2 = 0;
			for (m = 0; m < nla; m++) {
				long long lo = laoff[m] - lasz[m], hi = laoff[m];
				if (lbad_addr[j] > lo && lbad_addr[j] <= hi) {
					if (!found || (hi - lo) > (b2 - a2)) {
						a2 = lo; b2 = hi; found = 1;
					}
				}
			}
			if (found) {
				if (a1 < b2 && a2 < b1)
					lbad[i] = 1;
			} else if (loff[i] <= lbad_addr[j]) {
				lbad[i] = 1;
			}
		}
	}
}

static int nstslot;

static void scanstcalls(Node *n, int *frame)
{
	if (!n)
		return;
	if ((n->op == 45 || n->op == 46) && n->sslot == 0) {
		*frame += (n->ssz + 15) & ~15;
		n->sslot = *frame;
		nstslot++;
	}
	scanstcalls(n->l, frame);
	if (is_binary(n->op))
		scanstcalls(n->r, frame);
}

/* есть ли обращения к кадру (REG r5) */
static int uses_fb(Node *n)
{
	int po;
	if (!n)
		return 0;
	if (n->op == 23 && is_slotplus(n->l, &po) && ppromoted(po))
		return 0;       /* параметр в переменной: кадр не нужен */
	{
		long long lo;
		if (slotoff(n, &lo) && lpromoted(lo))
			return 0;       /* локал в переменной: кадр не нужен */
	}
	if (is_framereg(n))
		return 1;
	return uses_fb(n->l) || uses_fb(n->r);
}

static void scanparams(Node *n)
{
	int off;
	if (!n)
		return;
	if (n->op == 23 && n->l && is_slotplus(n->l, &off)) {
		if (has_vararg && off >= va_off)
			return;
		addparam(off, objbytes(n->ty), n->ty);
		return;
	}
	if (is_slotplus(n, &off)) {
		if (has_vararg && off >= va_off)
			return;
		/* адрес параметра: ширина -- у объекта под указателем */
		addparam(off, objbytes(deref_ty(n->ty)), deref_ty(n->ty));
	}
	scanparams(n->l);
	scanparams(n->r);
}

/* ширина объекта в байтах: указатель -- SZPOINT, остальное -- по типу */
static int objbytes(int ty)
{
	if (is_pointer(ty))
		return (SZPOINT(ty) + 7) / SZCHAR;
	return tybytes(ty);
}

static int nowrapv;             /* -fno-wrapv: без заворота signed int overflow */

/* отслеживание максимальной разрядности временных tN внутри базового блока */
#define TBW_MAX 256
static unsigned char tbw[TBW_MAX];   /* известная ширина в битах (0 = неизвестно) */
static unsigned char tsgn[TBW_MAX];  /* 1 = signed, 2 = unsigned, 0 = неизвестно */
static unsigned char taln_m[TBW_MAX]; /* известный модуль выравнивания tN (степень 2, <=16) */
static unsigned char taln_r[TBW_MAX]; /* известный остаток tN mod taln_m */
static void tbw_reset(void)
{
	memset(tbw, 0, sizeof(tbw));
	memset(tsgn, 0, sizeof(tsgn));
	memset(taln_m, 0, sizeof(taln_m));
	memset(taln_r, 0, sizeof(taln_r));
}

/* маска ширины b: для 32/64 используем глобальные _M32/_M64 */
static void emit_mask(int b)
{
	int i;
	if (b == 32) { printf("_M32"); return; }
	if (b == 64) { printf("_M64"); return; }
	if (b < 64) {
		printf("0x%llx", (1ULL << b) - 1);
		return;
	}
	printf("0x");
	for (i = 0; i < b / 4; i++)
		putchar('f');
}

/* U(x, b) и W(x, b) прямо в выражении, без вызова функции:
 * u_open/u_close -- ((x) & маска), w_open/w_close -- (((x) + 2^(b-1) & маска) - 2^(b-1)) */
static void u_open(void) { printf("(("); }
static void u_close(int b)
{
	printf(") & ");
	emit_mask(b);
	putchar(')');
}
static void w_open(void) { printf("((("); }
static void w_close(int b)
{
	if (b == 32)
		printf(") + _S32 & _M32) - _S32)");
	else if (b == 64)
		printf(") + _S64 & _M64) - _S64)");
	else {
		if (b < 64)
			printf(") + 0x%llx & ", 1ULL << (b - 1));
		else
			printf(") + (1 << %d) & ", b - 1);
		emit_mask(b);
		if (b < 64)
			printf(") - 0x%llx)", 1ULL << (b - 1));
		else
			printf(") - (1 << %d))", b - 1);
	}
}

/*
 * Память через представления memoryview (подход cpyast): на каждый формат --
 * по представлению на каждый сдвиг адреса по модулю размера (_VI = [_VI0,
 * _VI1, _VI2, _VI3] и т.д.), невыровненный адрес -- представление со
 * сдвигом a & (n-1), индекс a >> log2(n). Сдвиг, известный при компиляции
 * (статика, кадр fb -- по 16, константы, i << k), -- сразу _VIk[a >> 2];
 * иначе _VI[(qa := a) & 3][qa >> 2]. Если в адресе есть вызов (он может
 * нарастить кучу и пересобрать представления) -- только вторая форма:
 * список _VI берётся до вычисления адреса, но индексируется после.
 */
enum { AK_CONST, AK_FB, AK_EXPR };
static int noviews;             /* -noviews: прежние _ld/_st через struct */
static int nofuse;              /* -nofuse: без свёртки копий через слот (fuse_pk) */
static int faligned = 1;        /* естественное выравнивание по умолчанию; -funaligned отключает */

static int has_call(Node *n)
{
	if (!n) return 0;
	if (n->op >= 41 && n->op <= 46) return 1;
	if (is_leaf(n->op)) return 0;
	return has_call(n->l) || (is_binary(n->op) && has_call(n->r));
}

/* модуль m (степень двойки, <= 16) и остаток r адреса, известные статически */
static void aln(Node *n, int *m, long long *r)
{
	int m1, m2;
	long long r1, r2;
	*m = 1; *r = 0;
	if (!n) return;
	switch (n->op) {
	case 4:
		if (!n->name[0]) { *m = 16; *r = n->val & 15; }
		else {
			long long a = static_addr(n->name);
			if (a >= 0) { *m = 16; *r = (a + n->val) & 15; }
		}
		return;
	case 6:
		if (n->rval == 5) { *m = 16; *r = 0; }     /* fb выровнен по 16 */
		return;
	case 8:
		if (n->rval >= 0 && n->rval < TBW_MAX && taln_m[n->rval] > 1) {
			*m = taln_m[n->rval];
			*r = taln_r[n->rval];
		}
		return;
	case 37:
		if (n->l && (is_pointer(n->ty) || tybits(n->ty) >= tybits(n->l->ty)))
			aln(n->l, m, r);
		return;
	case 10: case 11:
		aln(n->l, &m1, &r1);
		aln(n->r, &m2, &r2);
		*m = m1 < m2 ? m1 : m2;
		*r = (n->op == 10 ? r1 + r2 : r1 - r2) & (*m - 1);
		return;
	case 18:                                /* x << k */
		if (n->r && n->r->op == 4 && !n->r->name[0] && n->r->val >= 0 && n->r->val < 8) {
			aln(n->l, &m1, &r1);
			*m = m1 << n->r->val;
			if (*m > 16) *m = 16;
			*r = (r1 << n->r->val) & (*m - 1);
		}
		return;
	case 14:                                /* x * c */
		if (n->r && n->r->op == 4 && !n->r->name[0] && n->r->val > 0) {
			long long c = n->r->val, lo = c & -c;
			aln(n->l, &m1, &r1);
			*m = (int)(m1 * lo > 16 ? 16 : m1 * lo);
			*r = (r1 * c) & (*m - 1);
		}
		return;
	}
}

/* буква формата представления; 0 -- нет (16 байт) */
static char vletter(int ty, int store)
{
	int n = objbytes(ty), b = tybits(ty), base = tybase(ty);
	if (is_pointer(ty)) return 'Q';
	if (base == T_FLOAT) return 'f';
	if (base == T_DOUBLE || base == T_LDOUBLE) return 'd';
	if (n == 16) return 0;
	if (store || is_unsigned(ty) || b != 8 * n)
		return n == 1 ? 'B' : n == 2 ? 'H' : n == 4 ? 'I' : 'Q';
	return n == 1 ? 'b' : n == 2 ? 'h' : n == 4 ? 'i' : 'q';
}

static void print_addr(int ak, long long av, Node *ae, int ty)
{
	if (ak == AK_CONST) printf("%lld", av);
	else if (ak == AK_FB) printf("fb-%lld", av);
	else emit_expr(ae, ae ? ae->ty : ty);
}

/* проверка, можно ли обратиться через базовый выровненный _V<L>0[idx] */
static int can_vref(char L, int n, int ak, long long av, Node *ae, int unal)
{
	int m;
	long long r;
	if (L == 'B')
		return 1;                       /* HEAP[addr] безопасен всегда */
	if (ak == AK_EXPR && has_call(ae))
		return 0;                       /* вызов может пересобрать HEAP */
	if (n == 1)
		return 1;                       /* _Vb0[addr] всегда выровнен */
	if (ak == AK_CONST) { m = 16; r = av & 15; }
	else if (ak == AK_FB) { m = 16; r = (-av) & 15; }
	else { aln(ae, &m, &r); if (faligned && !unal && m < n) { m = n; r = 0; } }
	return m >= n && (r & (n - 1)) == 0;
}

/* обращение к выровненному объекту типа ty: печатает "HEAP[a]" или "_V<L>0[a >> sh]" */
static void emit_vref(char L, int n, int ak, long long av, Node *ae, int ty)
{
	int sh = n == 1 ? 0 : n == 2 ? 1 : n == 4 ? 2 : 3;
	if (L == 'B') {                         /* байт без знака -- сам HEAP */
		printf("HEAP[");
		print_addr(ak, av, ae, ty);
		putchar(']');
		return;
	}
	printf("_V%c0[", L);
	if (ak == AK_CONST) printf("%lld", av >> sh);
	else {
		if (sh) putchar('(');
		print_addr(ak, av, ae, ty);
		if (sh) printf(") >> %d", sh);
	}
	putchar(']');
}

/* чтение: 1 -- выведено через 9 базовых вьюх, 0 -- откат к _ldN (struct.Struct) */
static int emit_vload(int ty, int ak, long long av, Node *ae, int unal)
{
	char L = vletter(ty, 0);
	int n = objbytes(ty), b = tybits(ty);
	if (noviews || !L || !can_vref(L, n, ak, av, ae, unal)) return 0;
	if (!is_pointer(ty) && !is_float(ty) && !is_unsigned(ty) && b != 8 * n) {
		w_open();
		emit_vref(L, n, ak, av, ae, ty);
		w_close(b);
		return 1;
	}
	emit_vref(L, n, ak, av, ae, ty);
	return 1;
}

/* префикс чтения объекта типа ty из HEAP по адресу.
 * Возвращает вид суффикса: 0 = ")", 1 = ")[0]", 2 = ")[0], b)". */
static int emit_load_pre(int ty)
{
	int n = objbytes(ty), b = tybits(ty), base = tybase(ty);
	if (is_pointer(ty)) { printf("_ld8(HEAP, "); return 1; }
	if (base == T_FLOAT) { printf("_ldf(HEAP, "); return 1; }
	if (base == T_DOUBLE || base == T_LDOUBLE) {
		printf("_ldd(HEAP, ");
		return 1;
	}
	if (n == 16) {
		printf(is_unsigned(ty) ? "_ldu16(" : "_ld16(");
		return 0;
	}
	if (is_unsigned(ty)) { printf("_ld%d(HEAP, ", n); return 1; }
	if (b == 8 * n) { printf("_lds%d(HEAP, ", n); return 1; }
	w_open();
	printf("_ld%d(HEAP, ", n);
	return 2;
}
static void emit_load_post(int ty, int k)
{
	if (k == 1) printf(")[0]");
	else if (k == 2) { printf(")[0]"); w_close(tybits(ty)); }
	else printf(")");
}

/* запись rhs в объект lhs = UMUL(адрес): единственное место заворота */
static void emit_mem_store(Node *lhs, Node *rhs, int rty)
{
	long long off;
	int ty = lhs->ty;
	int n = objbytes(ty), b = tybits(ty), base = tybase(ty);
	char L = vletter(ty, 1);

	if (lhs->op == 2 && gpromoted(lhs->name)) {
		printf("G%s = ", lhs->name);
		emit_wrapped(rhs, ty);
		return;
	}
	if (slotoff(lhs, &off) && lpromoted(off)) {
		printf("l%lld = ", off);
		emit_wrapped(rhs, ty);
		return;
	}

	if (!noviews && L) {
		/* VIEW[INDEX] = значение; без маски если значение уже в диапазоне типа */
		int ak = AK_EXPR, nomask = 0;
		long long av = 0;
		Node *ae = NULL;
		if (is_float(ty))
			nomask = 1;
		else if (is_pointer(ty))
			nomask = inrange(rhs, T_ULONGLONG);
		else if (b == 8 * n) {
			if (rhs && rhs->op == 8) {
				int r = (int)rhs->rval;
				if (r >= 0 && r < TBW_MAX && tbw[r] > 0 && tbw[r] <= b &&
				    (tsgn[r] == 2 || (tsgn[r] == 1 && !nowrapv))) {
					nomask = 1;
					if (tsgn[r] == 1)
						L = (n == 1 ? 'b' : n == 2 ? 'h' : n == 4 ? 'i' : 'q');
					/* tsgn[r] == 2 -> unsigned L ('B'/'H'/'I'/'Q') */
				}
			} else if (inrange(rhs, ty)) {
				nomask = 1;
				L = vletter(ty, 0);     /* _Vb/_Vh/_Vi/_Vq для знаковых */
			}
		}
		if (lhs->op == 2) {
			av = static_addr(lhs->name);
			if (av < 0) {
				fprintf(stderr, "cc2.python: unknown static object '%s'\n",
				    lhs->name);
				exit(1);
			}
			av += (long long)lhs->val;
			ak = AK_CONST;
		} else if (lhs->op == 8) {
			ak = AK_FB; av = mtoff[memtemp(lhs)];
		} else if (slotoff(lhs, &off)) {
			ak = AK_FB; av = off;
		} else
			ae = lhs->l;
		if (can_vref(L, n, ak, av, ae, lhs->op == 23 && lhs->rval != 0)) {
			emit_vref(L, n, ak, av, ae, ty);
			printf(" = ");
			if (!nomask) putchar('(');
			emit_expr(rhs, rty);
			if (!nomask) {
				printf(") & ");
				if (is_pointer(ty)) printf("_M64");
				else emit_mask(b);
			}
			return;
		}
	}

	if (is_pointer(ty)) printf("_st8(HEAP, ");
	else if (base == T_FLOAT) printf("_stf(HEAP, ");
	else if (base == T_DOUBLE || base == T_LDOUBLE) printf("_std(HEAP, ");
	else if (n == 16) printf("_st16(");
	else printf("_st%d(HEAP, ", n);

	if (lhs->op == 2) {
		long long a = static_addr(lhs->name);
		if (a < 0) {
			fprintf(stderr, "cc2.python: unknown static object '%s'\n",
			    lhs->name);
			exit(1);
		}
		printf("%lld", a + (long long)lhs->val);
	} else if (lhs->op == 8)
		printf("fb-%d", mtoff[memtemp(lhs)]);
	else if (slotoff(lhs, &off))
		printf("fb-%lld", off);
	else
		emit_expr(lhs->l, lhs->l ? lhs->l->ty : ty);

	printf(", ");
	if (n != 16 && !is_float(ty)) {
		int nomask = is_pointer(ty) ? inrange(rhs, T_ULONGLONG)
		                            : (is_unsigned(ty) && inrange(rhs, ty));
		if (!nomask) putchar('(');
		emit_expr(rhs, rty);
		if (!nomask) {
			printf(") & ");
			if (is_pointer(ty)) printf("_M64");
			else emit_mask(b);
		}
	} else {
		emit_expr(rhs, rty);
	}
	printf(")");
}

/* аргументы вызова: цепочка CM и обёртки FUNARG */
static void flatten_args(Node *n, Node **out, int *cnt)
{
	if (!n || *cnt >= 64)
		return;
	if (n->op == 48) {                      /* CM */
		flatten_args(n->l, out, cnt);
		flatten_args(n->r, out, cnt);
		return;
	}
	if (n->op == 57) {                     /* FUNARG */
		if (n->l)
			out[(*cnt)++] = n->l;
		return;
	}
	out[(*cnt)++] = n;                     /* старый стиль: аргумент напрямую */
}

/* выравнивание объекта в байтах -- из того же macdefs.h, что у фронтенда */
static int talign_b(int ty)
{
	if (is_pointer(ty))
		return ALPOINT / SZCHAR;
	switch (tybase(ty)) {
	case T_CHAR: case T_UCHAR: return ALCHAR / SZCHAR;
	case T_SHORT: case T_USHORT: return ALSHORT / SZCHAR;
	case T_INT: case T_UNSIGNED: return ALINT / SZCHAR;
	case T_LONG: case T_ULONG: return ALLONG / SZCHAR;
	case T_LONGLONG: case T_ULONGLONG: return ALLONGLONG / SZCHAR;
	case T_FLOAT: return ALFLOAT / SZCHAR;
	case T_DOUBLE: case T_LDOUBLE: return ALDOUBLE / SZCHAR;
	}
	return ALPOINT / SZCHAR;
}

/* сколько байт занимает аргумент в области параметров */
static int argadvance(int ty)
{
	int s = objbytes(ty);
	if (s < 4) s = 4;
	return (s + 3) & ~3;
}

/* запись аргумента _m[off] в слот параметра типа ty по адресу fb+off */
static void emit_param_store(int off, int ty)
{
	int n, b, base, i;
	if (ty == PTY_STRUCT) {
		/* копия структуры (bytearray) от вызывающего */
		i = pidx(off);
		printf("HEAP[fb+%d:fb+%d] = p%d", off, off + pw[i], off);
		return;
	}
	n = objbytes(ty); b = tybits(ty); base = tybase(ty);
	if (is_pointer(ty))
		printf("_st8(HEAP, fb+%d, p%d & _M64)",
		    off, off);
	else if (base == T_FLOAT)
		printf("_stf(HEAP, fb+%d, p%d)", off, off);
	else if (base == T_DOUBLE || base == T_LDOUBLE)
		printf("_std(HEAP, fb+%d, p%d)", off, off);
	else if (n == 16)
		printf("_st16(fb+%d, p%d)", off, off);
	else {
		printf("_st%d(HEAP, fb+%d, p%d & ", n, off, off);
		emit_mask(b);
		printf(")");
	}
}


/* структура/объединение (не указатель на неё) */
static int is_sou(int ty)
{
	return !is_pointer(ty) && (tybase(ty) == 15 || tybase(ty) == 16);
}

/* выражение-адрес без побочных эффектов и вызовов: можно вычислить дважды */
static int pure_addr(Node *n)
{
	if (!n) return 0;
	switch (n->op) {
	case 2: case 4: case 6: case 7: case 8:
		return 1;
	case 10: case 11: case 14: case 15: case 16: case 18: case 19:
		return pure_addr(n->l) && pure_addr(n->r);
	case 23: case 37: case 58:
		return pure_addr(n->l);
	}
	return 0;
}

/*
 * Копия через выровненный слот (memcpy, STASG) от cc0 для невыровненного
 * доступа: член упакованной структуры, *(T *)(p + k), упакованное битовое
 * поле.  Чтение -- STASG(слот <- A, k), затем единственное чтение слота;
 * запись -- слот = V, затем STASG(B <- слот).  Для k = 2/4/8 пара
 * сворачивается в одно обращение struct (_ldN/_stN) прямо по A или B:
 * слота нет, значение сразу в переменной Питона.
 */
static int frame_addr(Node *n, long long *c)
{
	if (!n || n->op != 11 || !n->l || n->l->op != 6 || n->l->rval != 5 ||
	    !n->r || n->r->op != 4)
		return 0;
	*c = n->r->val;
	return 1;
}

/*
 * Слот: 'F' -- место кадра fb-c (pcc переиспользует его между
 * операторами, поэтому ссылки считаются только в окне операторов);
 * 'T' -- TEMP с взятым адресом (cc0 -xtemps; номер уникален в функции).
 */
typedef struct { int kind; long long v; } PkKey;

static int pk_addr(Node *a, PkKey *k)
{
	if (frame_addr(a, &k->v)) {
		k->kind = 'F';
		return 1;
	}
	if (a && a->op == 58 && a->l && a->l->op == 8) {
		k->kind = 'T';
		k->v = a->l->rval;
		return 1;
	}
	return 0;
}

static int pk_obj(Node *o, PkKey *k)
{
	if (!o)
		return 0;
	if (o->op == 23)
		return pk_addr(o->l, k);
	if (o->op == 8) {
		k->kind = 'T';
		k->v = o->rval;
		return 1;
	}
	if (o->op == 7 && o->rval == 5) {
		k->kind = 'F';
		k->v = -o->val;
		return 1;
	}
	return 0;
}

static int pk_same(PkKey *a, PkKey *b)
{
	return a->kind == b->kind && a->v == b->v;
}

/* типизированное обращение к другому месту кадра задевает слот 'F' */
static void pk_hit(long long x, int w, PkKey *c, int k, int *other)
{
	if (c->kind == 'F' && x != c->v && -x < -c->v + k && -c->v < -x + w)
		(*other)++;
}

static void pk_count(Node *n, PkKey *c, int k, int *exact, int *other)
{
	PkKey x;

	if (!n)
		return;
	if (pk_addr(n, &x)) {                  /* адрес слота (в т.ч. утёкший) */
		if (pk_same(&x, c))
			(*exact)++;
		return;
	}
	if (n->op == 8 || (n->op == 7 && n->rval == 5)) {
		if (pk_obj(n, &x) && pk_same(&x, c))
			(*exact)++;
		else if (n->op == 7)
			pk_hit(-n->val, objbytes(n->ty), c, k, other);
		return;
	}
	if (n->op == 23 && frame_addr(n->l, &x.v))
		pk_hit(x.v, objbytes(n->ty), c, k, other);
	if (n->op == 50) {
		if (n->l && n->l->op == 23 && frame_addr(n->l->l, &x.v))
			pk_hit(x.v, n->ssz, c, k, other);
		if (frame_addr(n->r, &x.v))
			pk_hit(x.v, n->ssz, c, k, other);
	}
	if (is_leaf(n->op))
		return;
	pk_count(n->l, c, k, exact, other);
	if (is_binary(n->op))
		pk_count(n->r, c, k, exact, other);
}

/* узел чтения слота в дереве (UMUL адреса слота, TEMP, OREG кадра) */
static Node *pk_find_read(Node *n, PkKey *c)
{
	PkKey x;
	Node *r;

	if (!n)
		return NULL;
	if ((n->op == 23 || n->op == 8 || n->op == 7) && pk_obj(n, &x) &&
	    pk_same(&x, c))
		return n;
	if (is_leaf(n->op))
		return NULL;
	if ((r = pk_find_read(n->l, c)) != NULL)
		return r;
	return is_binary(n->op) ? pk_find_read(n->r, c) : NULL;
}

/* дерево без присваиваний и вызовов (кроме корневого присваивания) */
static int pk_quiet(Node *n, int root)
{
	if (!n || is_leaf(n->op))
		return 1;
	if (n->op >= 41 && n->op <= 46)
		return 0;
	if (n->op == 49 || n->op == 50)
		if (!root)
			return 0;
	return pk_quiet(n->l, 0) && (!is_binary(n->op) || pk_quiet(n->r, 0));
}

/* оператор: присваивание и вызов разрешены только на верхнем уровне */
static int pk_quiet_stmt(Node *n)
{
	if (n && n->op == 49)
		return pk_quiet(n->l, 0) && pk_quiet_stmt(n->r);
	if (n && n->op >= 41 && n->op <= 46)
		return pk_quiet(n->l, 0) && (!is_binary(n->op) || pk_quiet(n->r, 0));
	return pk_quiet(n, 1);
}

/* STASG в слот кадра (копия чтения другого слота) */
static int pk_isload(Node *n)
{
	PkKey x;

	return n && n->op == 50 && pk_obj(n->l, &x);
}

/*
 * Ссылки на слот: 'F' -- в операторах from..to (окно одного выражения
 * cc0, то же смещение дальше -- уже другой слот), 'T' -- во всей функции.
 */
static int pk_refs(int from, int to, PkKey *c, int k, int *other)
{
	int i, exact = 0;

	*other = 0;
	if (c->kind == 'T')
		from = 0, to = nitems - 1;
	for (i = from; i <= to && i < nitems; i++)
		if (items[i].kind == 0)
			pk_count(items[i].n, c, k, &exact, other);
	return exact;
}

static void pk_drop(int i)
{
	memmove(&items[i], &items[i + 1], (nitems - i - 1) * sizeof items[0]);
	nitems--;
}

static int nfused;

/* узел становится чтением/записью по адресу a (может быть невыровнен) */
static void pk_at(Node *o, Node *a)
{
	o->op = 23;
	o->val = 0;
	o->l = a;
	o->r = NULL;
	o->rval = 1;
}

static void fuse_pk1(void);

/* до неподвижной точки: свёртка записи открывает свёртку чтения перед ней */
static void fuse_pk(void)
{
	int before;

	do {
		before = nfused;
		fuse_pk1();
	} while (nfused != before);
}

static void fuse_pk1(void)
{
	int i, other, k;
	PkKey c, c2, x;
	Node *s, *n, *rd;

	for (i = 0; i + 1 < nitems; i++) {
		if (items[i].kind != 0 || items[i + 1].kind != 0)
			continue;
		s = items[i].n;
		n = items[i + 1].n;
		/*
		 * чтение: STASG(слот <- A, k); [другие такие же копии;]
		 * оператор, читающий слот.  Копии между пишут только в свои
		 * слоты, A они не задевают; вызов -- только на верхнем уровне
		 * оператора, его аргументы вычисляются раньше.
		 */
		if (s->op == 50 && (k = s->ssz) && (k == 2 || k == 4 || k == 8) &&
		    pk_obj(s->l, &c) && pk_quiet(s->r, 0)) {
			int j = i + 1;

			while (j < nitems && items[j].kind == 0 &&
			    pk_isload(items[j].n) && !pk_find_read(items[j].n, &c))
				j++;
			if (j < nitems && items[j].kind == 0 &&
			    pk_quiet_stmt(items[j].n) &&
			    pk_refs(i, j, &c, k, &other) == 2 && other == 0 &&
			    (rd = pk_find_read(items[j].n, &c)) != NULL &&
			    objbytes(rd->ty) == k) {
				pk_at(rd, s->r);
				pk_drop(i);
				nfused++;
				i--;
				continue;
			}
		}
		/* запись: слот = V; STASG(B <- слот, k) [; слот] */
		if (s->op == 49 && pk_obj(s->l, &c) && n->op == 50 &&
		    (k = n->ssz) && (k == 2 || k == 4 || k == 8) &&
		    objbytes(s->l->ty) == k && pk_addr(n->r, &c2) &&
		    pk_same(&c, &c2) && n->l &&
		    ((n->l->op == 23 && pure_addr(n->l->l)) || n->l->op == 2) &&
		    pk_quiet(s->r, 0)) {
			int ex = pk_refs(i, i + 2, &c, k, &other), dead = 0;
			Node *d = i + 2 < nitems && items[i + 2].kind == 0 ?
			    items[i + 2].n : NULL;

			if (other != 0)
				continue;
			while (d && d->op == 37)        /* значение без пользы */
				d = d->l;
			if (ex == 3 && d && pk_obj(d, &x) && pk_same(&x, &c) &&
			    (d->op == 23 || d->op == 8 || d->op == 7))
				dead = 1;
			else if (ex != 2)
				continue;
			if (n->l->op == 2) {    /* статический объект */
				int ty = s->l->ty;
				s->l = n->l;
				s->l->ty = ty;
			} else
				pk_at(s->l, n->l->l);
			if (dead)
				pk_drop(i + 2);
			pk_drop(i + 1);
			nfused++;
		}
	}
}

/* адрес структуры-lvalue (левая часть STASG) */
static void emit_saddr(Node *lv)
{
	if (lv && lv->op == 23) {
		emit_expr(lv->l, lv->l->ty);
		return;
	}
	if (lv && lv->op == 2) {
		long long a = static_addr(lv->name);
		if (a < 0) {
			fprintf(stderr, "cc2.python: unknown static object '%s'\n",
			    lv->name);
			exit(1);
		}
		printf("%lld", a + (long long)lv->val);
		return;
	}
	fprintf(stderr, "cc2.python: struct assignment to unsupported lvalue (op %d)\n",
	    lv ? lv->op : -1);
	exit(1);
}

static Node *saddr_expr(Node *lv)
{
	return lv && lv->op == 23 ? lv->l : lv;
}

/* STASG как оператор: HEAP[d:d+k] = HEAP[s:s+k] (срез копирует, перекрытие
 * не мешает); со сложными адресами -- через _stasg */
static void emit_stasg_stmt(Node *n)
{
	int k = n->ssz;
	if (k <= 0) {
		fprintf(stderr, "cc2.python: struct assignment without size\n");
		exit(1);
	}
	if (pure_addr(saddr_expr(n->l)) && pure_addr(n->r)) {
		printf("HEAP[(");
		emit_saddr(n->l);
		printf("):(");
		emit_saddr(n->l);
		printf(") + %d] = HEAP[(", k);
		emit_expr(n->r, n->r->ty);
		printf("):(");
		emit_expr(n->r, n->r->ty);
		printf(") + %d]", k);
		return;
	}
	printf("_stasg(");
	emit_saddr(n->l);
	printf(", ");
	emit_expr(n->r, n->r->ty);
	printf(", %d)", k);
}

/* диапазон всех значений типа src является подмножеством диапазона dst */
static int type_fits(int src, int dst)
{
	int sb, db, su, du;
	if (src == dst)
		return 1;
	if (is_float(src) || is_float(dst))
		return 0;
	if (is_pointer(src))
		return is_pointer(dst) || (is_unsigned(dst) && tybits(dst) >= 64);
	if (is_pointer(dst))
		return is_unsigned(src) && tybits(src) > 0 && tybits(src) <= 64;
	sb = tybits(src);
	db = tybits(dst);
	if (sb == 0 || db == 0)
		return 0;
	su = is_unsigned(src);
	du = is_unsigned(dst);
	if (su == du)
		return sb <= db;
	if (su && !du)
		return sb < db;
	return 0;
}

/* значение rhs уже лежит в диапазоне типа ty (заворот не нужен) */
static int inrange(Node *r, int ty)
{
	if (!r)
		return 0;
	if (is_compare(r->op))
		return 1;
	switch (r->op) {
	case 4:
		if (r->name[0])
			return is_pointer(ty) || tybits(ty) >= 64;
		if (is_pointer(ty))
			return r->val >= 0;
		if (is_unsigned(ty))
			return r->val >= 0 && (tybits(ty) >= 64 ||
			    r->val < (1LL << tybits(ty)));
		return tybits(ty) >= 64 || (r->val >= -(1LL << (tybits(ty) - 1)) &&
		    r->val < (1LL << (tybits(ty) - 1)));
	case 6:         /* REG (fb): адрес кадра в HEAP */
		return is_pointer(ty) || tybits(ty) >= 64;
	case 41: case 42:       /* своя функция: возврат завёрнут */
		return type_fits(r->ty, ty) && r->l && r->l->op == 4 &&
		    is_defined_fn(r->l->name);
	case 8:         /* TEMP: завёрнут при своём присваивании */
		return type_fits(r->ty, ty);
	case 2:         /* глобал в Питоне: тоже */
		return type_fits(r->ty, ty) && gpromoted(r->name);
	case 23:        /* загрузка из памяти или промоутнутого параметра */
		return type_fits(r->ty, ty);
	case 37: {      /* SCONV: W()/U(), кроме тождества signed -> шире */
		int sb = r->l ? tybase(r->l->ty) : T_INT;
		if (!type_fits(r->ty, ty))
			return 0;
		if (is_pointer(r->ty) || is_unsigned(r->ty))
			return 1;
		if (!is_unsigned(sb) && tybits(sb) && tybits(sb) < tybits(r->ty))
			return inrange(r->l, r->l->ty);
		return 1;
	}
	case 12:        /* DIV */
		if (is_float(r->ty) || !type_fits(r->ty, ty))
			return 0;
		if (is_unsigned(r->ty))
			return 1;
		return inrange(r->l, r->ty) && r->r && r->r->op == 4 &&
		    !r->r->name[0] && r->r->val != 0 && r->r->val != -1;
	case 13:        /* MOD */
		if (is_float(r->ty) || !type_fits(r->ty, ty))
			return 0;
		if (is_unsigned(r->ty))
			return 1;
		return inrange(r->l, r->ty) && r->r && r->r->op == 4 &&
		    !r->r->name[0] && r->r->val != 0;
	case 19:        /* RSH */
		if (is_float(r->ty) || !type_fits(r->ty, ty))
			return 0;
		if (is_unsigned(r->ty))
			return 1;
		return inrange(r->l, r->ty) && r->r && r->r->op == 4 &&
		    !r->r->name[0] && r->r->val >= 0;
	case 15: {      /* AND */
		int b = tybits(ty);
		if (b == 0)
			return 0;
		if (r->r && r->r->op == 4 && !r->r->name[0] && r->r->val >= 0) {
			if (is_unsigned(ty) && (b >= 64 || r->r->val < (1LL << b)))
				return 1;
			if (!is_unsigned(ty) && (b >= 64 || r->r->val < (1LL << (b - 1))))
				return 1;
		}
		if (r->l && r->l->op == 4 && !r->l->name[0] && r->l->val >= 0) {
			if (is_unsigned(ty) && (b >= 64 || r->l->val < (1LL << b)))
				return 1;
			if (!is_unsigned(ty) && (b >= 64 || r->l->val < (1LL << (b - 1))))
				return 1;
		}
		return inrange(r->l, ty) && inrange(r->r, ty);
	}
	case 16: case 17:       /* OR / XOR */
		return inrange(r->l, ty) && inrange(r->r, ty);
	case 18: {      /* LSH: узкий tN << const в 64-бит (индексы массивов) */
		if (tybits(ty) == 64 && r->r && r->r->op == 4 && !r->r->name[0] &&
		    r->r->val >= 0 && r->r->val <= 31 &&
		    r->l && r->l->op == 8 && r->l->rval >= 0 && r->l->rval < TBW_MAX &&
		    tbw[r->l->rval] > 0) {
			int bw = tbw[r->l->rval], sg = tsgn[r->l->rval], k = (int)r->r->val;
			if (!is_unsigned(ty) && ((sg == 1 && bw + k <= 64) ||
			    (sg == 2 && bw + k <= 63)))
				return 1;
			if (is_unsigned(ty) && sg == 2 && bw + k <= 64)
				return 1;
		}
		return 0;
	}
	}
	return 0;
}

/* присваивание переменной (TEMP): заворот по типу -- как при записи
 * в память в старой модели ("заворот при записи") */
static void emit_wrapped(Node *rhs, int ty)
{
	int b = tybits(ty);
	if (is_pointer(ty) || is_float(ty) || b == 0 || inrange(rhs, ty)) {
		emit_expr(rhs, ty);
		return;
	}
	if (nowrapv && !is_unsigned(ty) && b >= 32 && rhs &&
	    (rhs->op == 10 || rhs->op == 11 || rhs->op == 14 ||
	     rhs->op == 18 || rhs->op == 21) &&
	    !is_unsigned(rhs->ty) && tybits(rhs->ty) == b) {
		emit_expr(rhs, ty);
		return;
	}
	if (is_unsigned(ty)) {
		putchar('(');
		emit_expr(rhs, ty);
		printf(") & ");
		emit_mask(b);
		return;
	}
	/* знаковый: ((x + 2^(b-1)) & (2^b - 1)) - 2^(b-1), без вызова W() */
	printf("((");
	emit_expr(rhs, ty);
	if (b == 32)
		printf(") + _S32 & _M32) - _S32");
	else if (b == 64)
		printf(") + _S64 & _M64) - _S64");
	else {
		if (b < 64)
			printf(") + 0x%llx & ", 1ULL << (b - 1));
		else
			printf(") + (1 << %d) & ", b - 1);
		emit_mask(b);
		if (b < 64)
			printf(") - 0x%llx", 1ULL << (b - 1));
		else
			printf(") - (1 << %d)", b - 1);
	}
}

static void emit_expr(Node *n, int ty)
{
	long long off;
	if (!n) { printf("None"); return; }
	switch (n->op) {
	case 45: case 46:
		if (n->sslot > 0) {             /* копия результата в свой слот */
			int s = n->sslot;
			n->sslot = -s;          /* сам вызов -- ниже, как CALL */
			printf("_stasg(fb-%d, ", s);
			emit_expr(n, ty);
			printf(", %d)", n->ssz);
			n->sslot = s;
			return;
		}
		/* FALLTHROUGH */
	case 41: case 42: {                    /* CALL / UCALL / STCALL / USTCALL */
		Node *args[64];
		int narg = 0, i;
		if ((n->op == 41 || n->op == 45) && n->r)
			flatten_args(n->r, args, &narg);
		if (!n->l || n->l->op != 4 || n->l->name[0] == 0) {
			/* через указатель: номер -> функция по _FTAB */
			printf("_FTAB[");
			emit_expr(n->l, n->l ? n->l->ty : ty);
			printf("](");
			for (i = 0; i < narg; i++) {
				if (i) printf(", ");
				emit_expr(args[i], args[i]->ty);
			}
			putchar(')');
			return;
		}
		printf("%s(", n->l->name);
		if (!is_defined_fn(n->l->name)) {
			/* внешняя (libc): обычные значения */
			for (i = 0; i < narg; i++) {
				if (i) printf(", ");
				emit_expr(args[i], args[i]->ty);
			}
		} else {
			/* своя функция: позиционные аргументы (раскладку
			 * параметров сверяет сама функция, см. main) */
			for (i = 0; i < narg; i++) {
				if (i) printf(", ");
				emit_expr(args[i], args[i]->ty);
			}
		}
		putchar(')');
		return;
	}
	case 4:
		/* константа беззнакового типа: во фронтенде она лежит в CONSZ со знаком */
		if (n->name[0] && !isdigit((unsigned char)n->name[0]) &&
		    n->name[0] != '-') {
			long long a = static_addr(n->name);
			if (is_defined_fn(n->name) || a < 0) {  /* адрес функции: номер */
				printf("%d", fn_id(n->name));
				return;
			}
			printf("%lld", a + (long long)n->val);
			return;
		}
		if (is_unsigned(n->ty)) {
			int b = tybits(n->ty);
			unsigned long long v = (unsigned long long)n->val;
			if (b > 0 && b < 64)
				v &= (1ULL << b) - 1;
			if (b > 64)     /* 128 бит: отрицательное -- через U() */
				printf("U(%lld, %d)", n->val, b);
			else
				printf("%llu", v);
		} else
			printf("%lld", n->val);
		return;
	case 5:                 /* FCON без исходного текста не доживает до сюда */
		fprintf(stderr, "cc2.python: float constant without source text\n");
		exit(1);
	case 2: {                               /* статический объект: по адресу */
		long long a = static_addr(n->name);
		int k;
		if (gpromoted(n->name)) {
			printf("G%s", n->name);
			return;
		}
		if (a >= 0 && is_sou(n->ty)) {          /* структура: её адрес */
			printf("%lld", a + (long long)n->val);
			return;
		}
		if (a < 0) {
			fprintf(stderr, "cc2.python: unknown static object '%s'\n",
			    n->name);
			exit(1);
		}
		if (emit_vload(n->ty, AK_CONST, a + (long long)n->val, NULL, 0))
			return;
		k = emit_load_pre(n->ty);
		printf("%lld", a + (long long)n->val);
		emit_load_post(n->ty, k);
		return;
	}
	case 8: {
		int m = memtemp(n), k;
		if (m < 0) {
			printf("t%d", (int)n->rval);
			return;
		}
		/* TEMP со взятым адресом: в слоте кадра */
		if (emit_vload(n->ty, AK_FB, mtoff[m], NULL, 0))
			return;
		k = emit_load_pre(n->ty);
		printf("fb-%d", mtoff[m]);
		emit_load_post(n->ty, k);
		return;
	}
	case 50:                                /* STASG: значение -- адрес цели */
		printf("_stasg(");
		emit_saddr(n->l);
		printf(", ");
		emit_expr(n->r, n->r->ty);
		printf(", %d)", n->ssz);
		return;
	case 51:                                /* STARG: копия байтов структуры */
		if (pure_addr(n->l)) {
			printf("HEAP[(");
			emit_expr(n->l, n->l->ty);
			printf("):(");
			emit_expr(n->l, n->l->ty);
			printf(") + %d]", n->ssz);
		} else {
			printf("_stv(");
			emit_expr(n->l, n->l->ty);
			printf(", %d)", n->ssz);
		}
		return;
	case 58: {                              /* ADDROF */
		int m = memtemp(n->l);
		if (m >= 0) {
			printf("(fb-%d)", mtoff[m]);
			return;
		}
		fprintf(stderr, "cc2.python: address of unsupported object (op %d)\n",
		    n->l ? n->l->op : -1);
		exit(1);
	}
	case 6:
		if (n->rval == 5) printf("fb");
		else printf("a%d", (int)n->rval);
		return;
	case 7:
		printf("a%d", (int)n->rval);
		return;
	case 23: {                              /* разыменование: загрузка по адресу */
		int ty2 = n->ty, k;
		if (tybits(ty2) == 0 && !is_float(ty2) && !is_pointer(ty2)) {
			/* не скаляр (структура и т.п.) -- не поддержано */
			emit_expr(n->l, ty);
			return;
		}
		{
			int po;
			if (is_slotplus(n->l, &po) && ppromoted(po)) {
				printf("p%d", po);     /* параметр в переменной */
				return;
			}
		}
		if (slotoff(n, &off) && lpromoted(off)) {
			printf("l%lld", off);
			return;
		}
		if (slotoff(n, &off) ? emit_vload(ty2, AK_FB, off, NULL, 0)
		    : emit_vload(ty2, AK_EXPR, 0, n->l, n->rval != 0))
			return;
		k = emit_load_pre(ty2);
		if (slotoff(n, &off)) printf("fb-%lld", off);
		else emit_expr(n->l, n->l ? n->l->ty : ty2);
		emit_load_post(ty2, k);
		return;
	}
	case 24:
		printf("-"); emit_expr(n->l, ty); return;
	case 20:
		printf("~"); emit_expr(n->l, ty); return;
	case 37: {                              /* SCONV: приведение к целевому типу */
		int tb, sb, bits;
		/* цель приведения -- own тип узла, а не тип объемлющего выражения */
		int tty = n->ty;
		if (is_pointer(tty)) {
			if (!n->l || is_pointer(n->l->ty) || is_unsigned(n->l->ty) ||
			    (n->l->op == 4 && !n->l->name[0] && n->l->val >= 0)) {
				emit_expr(n->l, n->l ? n->l->ty : tty);
				return;
			}
			u_open();
			emit_expr(n->l, n->l->ty);
			u_close(64);
			return;
		}
		tb = tybase(tty);
		sb = n->l ? tybase(n->l->ty) : T_INT;
		if (tb == T_FLOAT || tb == T_DOUBLE || tb == T_LDOUBLE) {
			/* целое -> float; float -> более узкий/широкий float */
			int srcfloat = (sb >= T_FLOAT && sb <= T_LDOUBLE);
			printf(tb == T_FLOAT ? "f32(" : "float(");
			if (srcfloat)
				emit_expr(n->l, n->l->ty);
			else if (is_unsigned(sb)) {
				u_open();
				emit_expr(n->l, n->l->ty);
				u_close(tybits(n->l->ty));
			} else
				emit_expr(n->l, n->l->ty);
			putchar(')');
			return;
		}
		if (sb == T_FLOAT || sb == T_DOUBLE || sb == T_LDOUBLE) {
			/* float -> целое: усечение к нулю, потом заворот */
			if (is_unsigned(tb)) u_open(); else w_open();
			printf("int(");
			emit_expr(n->l, n->l->ty);
			putchar(')');
			if (is_unsigned(tb)) u_close(tybits(tty)); else w_close(tybits(tty));
			return;
		}
		bits = tybits(tty);
		if (bits == 0) { emit_expr(n->l, n->l ? n->l->ty : ty); return; }
		if (is_unsigned(tb)) {
			/* беззнаковое уже в диапазоне более узкого беззнакового */
			if (n->l && is_unsigned(sb) && tybits(sb) &&
			    tybits(sb) <= bits && inrange(n->l, n->l->ty)) {
				emit_expr(n->l, n->l->ty);
				return;
			}
			u_open();
			emit_expr(n->l, n->l ? n->l->ty : ty);
			u_close(tybits(tty));
			return;
		}
		/* значение уже укладывается в целевой знаковый тип */
		if (n->l && ((!is_unsigned(sb) && tybits(sb) && tybits(sb) < bits) ||
		    inrange(n->l, tty))) {
			emit_expr(n->l, n->l->ty);
			return;
		}
		w_open();
		emit_expr(n->l, n->l ? n->l->ty : ty);
		w_close(bits);
		return;
	}
	case 49: {                              /* ASSIGN внутри выражения */
		if (n->l && n->l->op == 2 && gpromoted(n->l->name)) {
			printf("(G%s := ", n->l->name);
			emit_wrapped(n->r, n->l->ty);
			putchar(')');
			return;
		}
		if (n->l && slotoff(n->l, &off) && lpromoted(off)) {
			printf("(l%lld := ", off);
			emit_wrapped(n->r, n->l->ty);
			putchar(')');
			return;
		}
		if (n->l && (n->l->op == 23 || n->l->op == 2 ||
		    (n->l->op == 8 && memtemp(n->l) >= 0))) {
			int ty2 = n->l->ty;
			int base = tybase(ty2);
			int sz, sgn;
			if (is_pointer(ty2)) { sz = 8; sgn = 0; }
			else if (base == T_FLOAT) { sz = -4; sgn = 0; }
			else if (base == T_DOUBLE || base == T_LDOUBLE) { sz = -8; sgn = 0; }
			else { sz = objbytes(ty2); sgn = is_unsigned(ty2) ? 0 : 1; }
			printf("_asg(");
			if (n->l->op == 2) {
				long long a = static_addr(n->l->name);
				if (a < 0) {
					fprintf(stderr, "cc2.python: unknown static object '%s'\n",
					    n->l->name);
					exit(1);
				}
				printf("%lld", a + (long long)n->l->val);
			} else if (n->l->op == 8)
				printf("fb-%d", mtoff[memtemp(n->l)]);
			else if (slotoff(n->l, &off))
				printf("fb-%lld", off);
			else
				emit_expr(n->l->l, n->l->l ? n->l->l->ty : ty2);
			printf(", ");
			emit_expr(n->r, n->ty);
			printf(", %d, %d)", sz, sgn);
			return;
		}
		if (n->l && n->l->op == 8) {
			printf("(t%d := ", (int)n->l->rval);
			emit_wrapped(n->r, n->l->ty);
			putchar(')');
			return;
		}
		if (n->l && n->l->op == 6) {
			printf("(a%d := ", (int)n->l->val);
			emit_expr(n->r, n->ty);
			putchar(')');
			return;
		}
		emit_expr(n->r, n->ty);
		return;
	}
	case 38: case 52:
		emit_expr(n->l, ty); return;
	}
	if (is_binary(n->op)) {
		const char *op = opname(n->op);
		int uns, nb;
		/* сравнение: семантику задаёт тип операндов, а не int результата
		 * (иначе float-деление под сравнением шло бы как tdiv, а
		 * беззнаковое -- без маски) */
		if (is_compare(n->op) && n->l)
			ty = n->l->ty;
		/* обращённое фронтендом float-сравнение: !(a < b) != (a >= b) на NaN */
		if (is_compare(n->op) && n->fpswap && is_float(ty) &&
		    n->op >= 27 && n->op <= 30) {
			static const char *inv[] = { ">", ">=", "<", "<=" };   /* LE LT GE GT */
			printf("(not (");
			emit_expr(n->l, ty);
			printf(" %s ", inv[n->op - 27]);
			emit_expr(n->r, ty);
			printf("))");
			return;
		}
		/* ULE..UGT (31..34) -- беззнаковое сравнение, даже если фронтенд
		 * сузил операнды до знакового типа (int < 1UL -> UGE на int) */
		uns = is_unsigned(ty) || (n->op >= 31 && n->op <= 34);
		nb = tybits(ty);
		if (strcmp(op, "?") == 0) { emit_expr(n->l, ty); return; }
		/* float (32 бита) -- через struct (f32); double -- нативный float Python */
		if (is_f32(ty) && (n->op == 10 || n->op == 11 ||
		    n->op == 12 || n->op == 14)) {
			const char *fn = n->op == 10 ? "fadd" : n->op == 11 ? "fsub" :
			                 n->op == 12 ? "fdiv" : "fmul";
			printf("%s(", fn);
			emit_expr(n->l, ty);
			printf(", ");
			emit_expr(n->r, ty);
			putchar(')');
			return;
		}
		if (is_float(ty) && n->op == 12) {
			/* double: x/0 по IEEE (inf/nan), а не ZeroDivisionError */
			printf("ddiv(");
			emit_expr(n->l, ty);
			printf(", ");
			emit_expr(n->r, ty);
			putchar(')');
			return;
		}
		if (!is_float(ty) && !uns && (n->op == 12 || n->op == 13)) {
			/* знаковое деление: как в C -- к нулю, а не вниз.
			 * Без вызова tdiv/tmod: делимое (и делитель) -- в
			 * локальные qaN/qbN через :=, ветка по знаку. */
			int q = ++qnum;
			Node *dv = n->r;
			if (dv && dv->op == 4 && !dv->name[0] && dv->val != 0 &&
			    dv->val > -(1LL << 62) && dv->val < (1LL << 62)) {
				long long c = dv->val < 0 ? -dv->val : dv->val;
				int neg = dv->val < 0 && n->op == 12;
				int pw = (c & (c - 1)) == 0, k = 0;
				while (pw && (1LL << k) < c) k++;
				if (neg) printf("(-");
				printf("(qa%d", q);
				if (n->op == 12) {
					if (pw) printf(" >> %d", k); else printf(" // %lld", c);
				} else {
					if (pw) printf(" & %lld", c - 1); else printf(" %% %lld", c);
				}
				printf(" if (qa%d := ", q);
				emit_expr(n->l, ty);
				printf(") >= 0 else -(-qa%d", q);
				if (n->op == 12) {
					if (pw) printf(" >> %d", k); else printf(" // %lld", c);
				} else {
					if (pw) printf(" & %lld", c - 1); else printf(" %% %lld", c);
				}
				printf("))");
				if (neg) putchar(')');
				return;
			}
			/* делитель не константа: порядок вычисления операндов в C
			 * не задан -- сначала делитель (b), потом делимое (a) */
			if (n->op == 12) {
				printf("(qa%d // qb%d if ((qb%d := ", q, q, q);
				emit_expr(n->r, ty);
				printf(") > 0) == ((qa%d := ", q);
				emit_expr(n->l, ty);
				printf(") >= 0) else -(-qa%d // qb%d))", q, q);
			} else {
				printf("(qa%d %% qb%d if (qb%d := abs(", q, q, q);
				emit_expr(n->r, ty);
				printf(")) >= 0 and (qa%d := ", q);
				emit_expr(n->l, ty);
				printf(") >= 0 else -(-qa%d %% qb%d))", q, q);
			}
			return;
		}
		if (uns && (is_compare(n->op) || n->op == 19 ||
		    n->op == 12 || n->op == 13)) {
			/* точка наблюдения: маскируем только операнды, не гарантированно в [0, 2^N-1] */
			int nb2 = is_pointer(ty) ? 64 : nb;
			int uty = is_pointer(ty) ? T_ULONGLONG :
			          (nb2 == 8 ? T_UCHAR : nb2 == 16 ? T_USHORT :
			           nb2 == 32 ? T_UNSIGNED : T_ULONGLONG);
			int ml = !inrange(n->l, uty);
			int mr = !inrange(n->r, uty);
			if (!is_compare(n->op)) putchar('(');
			if (ml) u_open();
			emit_expr(n->l, ty);
			if (ml) u_close(nb2);
			printf(" %s ", n->op == 12 ? "//" : op);
			if (mr) u_open();
			emit_expr(n->r, ty);
			if (mr) u_close(nb2);
			if (!is_compare(n->op)) putchar(')');
			return;
		}
		/* остальные операции -- bigint без маски: она нужна только
		 * в точках наблюдения (маска коммутирует с + - * & | ^ <<). */
		putchar('(');
		emit_expr(n->l, ty);
		printf(" %s ", op);
		emit_expr(n->r, ty);
		putchar(')');
		return;
	}
	emit_expr(n->l, ty);
}

static int ind = 12;     /* отступ операторов: 12 в диспетчере, свой в структурном выводе */

static void emit_stmt(Node *n)
{
	if (!n) return;
	/* struct-присваивание как оператор: UMUL(STASG) или STASG */
	if (n->op == 23 && n->l && n->l->op == 50 && is_sou(n->ty))
		n = n->l;
	if (n->op == 50) {
		pads(ind);
		emit_stasg_stmt(n);
		putchar('\n');
		return;
	}
	if (n->op == 49) {  /* ASSIGN */
		if (n->l && (n->l->op == 23 || n->l->op == 2 ||
		    (n->l->op == 8 && memtemp(n->l) >= 0))) {  /* запись в объект */
			pads(ind);
			emit_mem_store(n->l, n->r, n->ty);
			putchar('\n');
			return;
		}
		if (n->l && n->l->op == 8) {
			int r = (int)n->l->rval;
			/* пропуск пустых самоприсваиваний tN = tN и безопасного расширения int->long long */
			if (n->r && n->r->op == 8 && n->r->rval == n->l->rval &&
			    (is_pointer(n->l->ty) || is_float(n->l->ty) || inrange(n->r, n->l->ty)))
				return;
			if (n->r && n->r->op == 37 && n->r->l && n->r->l->op == 8 &&
			    n->r->l->rval == n->l->rval &&
			    !is_pointer(n->l->ty) && !is_float(n->l->ty) &&
			    !is_float(n->r->l->ty) && !is_pointer(n->r->l->ty) &&
			    is_unsigned(n->l->ty) == is_unsigned(n->r->l->ty) &&
			    tybits(n->r->l->ty) > 0 && tybits(n->r->l->ty) <= tybits(n->l->ty)) {
				if (r >= 0 && r < TBW_MAX && tbw[r] == 0) {
					tbw[r] = (unsigned char)tybits(n->r->l->ty);
					tsgn[r] = is_unsigned(n->r->l->ty) ? 2 : 1;
				}
				return;
			}
			/* переменная: заворот по типу */
			int am = 1;
			long long ar = 0;
			if (r >= 0 && r < TBW_MAX)
				aln(n->r, &am, &ar);
			pads(ind);
			printf("t%d = ", r);
			emit_wrapped(n->r, n->l->ty);
			printf("\n");
			if (r >= 0 && r < TBW_MAX) {
				taln_m[r] = (unsigned char)am;
				taln_r[r] = (unsigned char)ar;
				int b = tybits(n->l->ty);
				if (is_pointer(n->l->ty) || is_float(n->l->ty) || b == 0) {
					tbw[r] = 0; tsgn[r] = 0;
				} else if (n->r && n->r->op == 37 && n->r->l &&
				    !is_pointer(n->r->l->ty) && !is_float(n->r->l->ty) &&
				    tybits(n->r->l->ty) > 0 && tybits(n->r->l->ty) < b &&
				    inrange(n->r->l, n->l->ty)) {
					tbw[r] = (unsigned char)tybits(n->r->l->ty);
					tsgn[r] = is_unsigned(n->r->l->ty) ? 2 : 1;
				} else if (n->r && n->r->op == 18 && n->r->r && n->r->r->op == 4 &&
				    !n->r->r->name[0] && n->r->r->val >= 0 && n->r->r->val <= 31 &&
				    n->r->l && n->r->l->op == 8 && n->r->l->rval >= 0 &&
				    n->r->l->rval < TBW_MAX && tbw[n->r->l->rval] > 0 &&
				    tbw[n->r->l->rval] + n->r->r->val <= b) {
					tbw[r] = (unsigned char)(tbw[n->r->l->rval] + n->r->r->val);
					tsgn[r] = tsgn[n->r->l->rval];
				} else {
					tbw[r] = (unsigned char)b;
					tsgn[r] = is_unsigned(n->l->ty) ? 2 : 1;
				}
			}
			return;
		}
		pads(ind);
		if (n->l && n->l->op == 6) {
			/* возврат: приведение к типу функции "как при присваивании"
			 * (C 6.8.6.4); вызывающий тогда получает значение в диапазоне */
			printf("a%d = ", (int)n->l->val);
			emit_wrapped(n->r, n->l->ty);
			printf("\n");
			return;
		}
		else {
			emit_expr(n->l, n->ty);
			printf(" = ");
		}
		emit_expr(n->r, n->ty);
		printf("\n");
		return;
	}
	if (n->op == 54) {  /* GOTO */
		pads(ind);
		printf("pc = %lld\n", n->l ? n->l->val : n->rval);
		pads(ind);
		printf("continue\n");
		return;
	}
	if (n->op == 35) {  /* CBRANCH: if cond goto label */
		pads(ind);
		printf("if (");
		/* логический контекст -- точка наблюдения для беззнакового */
		if (n->l && !is_pointer(n->l->ty) && is_unsigned(n->l->ty)) {
			u_open();
			emit_expr(n->l, n->l->ty);
			u_close(tybits(n->l->ty));
		} else
			emit_expr(n->l, n->l ? n->l->ty : 6);
		printf("):\n");
		pads(ind + 4);
		printf("pc = %lld\n", n->rval ? n->rval :
		       (n->r ? (n->r->name[0] ? strtoll(n->r->name, NULL, 10)
					      : n->r->val) : 0));
		pads(ind + 4);
		printf("continue\n");
		return;
	}
	/* значение без побочных эффектов -- не выдаём */
	if (n->op == 4 || n->op == 8 || n->op == 6 || n->op == 2)
		return;
	pads(ind);
	emit_expr(n, n->ty);
	printf("\n");
}

#include "cc2.python.struct.c"

/* Рантайм, вшиваемый в каждую сгенерированную программу. */
/* BEGIN GENERATED CRT -- tools/gen_crt.py, не править руками */
/* Auto-generated from LibPy by tools/gen_libpy.py */
/* libpy/stdio.py (24346 B) sha256:a0ab26683406f42b */
static void emit_libpy_stdio(void)
{
	static const char *src[] = {
		"_LIBPY_STDIO_SRC = \"import math\\nimport os\\nimport struct\\nimport sys\\nBUF_SIZE = 65536\\nBUFSIZ ",
		"= 8192\\n_IOFBF, _IOLBF, _IONBF = (0, 1, 2)\\n_FMT_CACHE_MAX = 512\\n_FMT_CACHE = {}\\n_S_F64_PACK =",
		" struct.Struct('<d').pack\\n_S_U64_UNPACK = struct.Struct('<Q').unpack\\ndef _default_on_error(msg",
		"):\\n raise RuntimeError(msg)\\ndef _default_set_errno(code):\\n return None\\ndef _detect_block_siz",
		"e():\\n try:\\n  bs = os.fstat(sys.stdout.fileno()).st_blksize\\n except Exception:\\n  bs = 0\\n ret",
		"urn bs if bs and bs > 0 else BUFSIZ\\ndef _detect_line_buffered():\\n try:\\n  return bool(sys.stdo",
		"ut.isatty())\\n except Exception:\\n  return False\\ndef _hex_round_up(raw, prec, lead, frac):\\n if",
		" prec >= len(raw):\\n  return False\\n digit = raw[prec]\\n if digit < '8':\\n  return False\\n if di",
		"git > '8' or any((c != '0' for c in raw[prec + 1:])):\\n  return True\\n if prec == 0:\\n  return l",
		"ead & 1 == 1\\n return int(frac[-1], 16) & 1 == 1\\ndef _hex_float(x, prec, alt):\\n bits = _S_U64_",
		"UNPACK(_S_F64_PACK(float(x)))[0]\\n bexp = bits >> 52 & 2047\\n mant = bits & (1 << 52) - 1\\n if b",
		"exp == 0 and mant == 0:\\n  exp = 0\\n  lead = 0\\n  raw = ''\\n elif bexp == 0:\\n  exp = -1022\\n  l",
		"ead = 0\\n  raw = f'{mant:013x}'\\n else:\\n  exp = bexp - 1023\\n  lead = 1\\n  raw = f'{mant:013x}'",
		"\\n if prec < 0:\\n  frac = raw.rstrip('0')\\n  if not frac:\\n   return f'0x{lead:x}.p{exp:+d}' if ",
		"alt else f'0x{lead:x}p{exp:+d}'\\n  return f'0x{lead:x}.{frac}p{exp:+d}'\\n if prec == 0:\\n  round",
		"_up = _hex_round_up(raw, 0, lead, '')\\n  frac = ''\\n elif len(raw) <= prec:\\n  round_up = False\\",
		"n  frac = raw + '0' * (prec - len(raw))\\n else:\\n  frac = raw[:prec]\\n  round_up = _hex_round_up",
		"(raw, prec, lead, frac)\\n if round_up:\\n  if prec == 0:\\n   lead += 1\\n  else:\\n   n = int(frac,",
		" 16) + 1\\n   if n >= 1 << 4 * prec:\\n    lead += 1\\n    frac = '0' * prec\\n   else:\\n    frac = ",
		"f'{n:0{prec}x}'\\n if prec == 0:\\n  return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:",
		"+d}'\\n return f'0x{lead:x}.{frac}p{exp:+d}'\\ndef _pad_raw(raw, flags, width):\\n if width is None",
		" or len(raw) >= width:\\n  return raw\\n pad = b' ' * (width - len(raw))\\n return raw + pad if '-'",
		" in flags else pad + raw\\ndef _pad_num_parts(prefix, body, flags, width, allow_zero):\\n raw = (p",
		"refix + body).encode('latin1')\\n if width is None or len(raw) >= width:\\n  return raw\\n pad = wi",
		"dth - len(raw)\\n if '-' in flags:\\n  return raw + b' ' * pad\\n if allow_zero and '0' in flags:\\n",
		"  return (prefix + '0' * pad + body).encode('latin1')\\n return b' ' * pad + raw\\ndef parse_fmt(r",
		"aw):\\n if isinstance(raw, str):\\n  raw = raw.encode('latin1')\\n parts = []\\n lit = bytearray()\\n",
		" i = 0\\n n = len(raw)\\n while i < n:\\n  ch = raw[i]\\n  if ch != 37:\\n   j = raw.find(37, i)\\n   ",
		"if j < 0:\\n    lit.extend(raw[i:])\\n    break\\n   lit.extend(raw[i:j])\\n   i = j\\n   continue\\n ",
		" if i + 1 >= n:\\n   lit.append(37)\\n   break\\n  if raw[i + 1] == 37:\\n   lit.append(37)\\n   i +=",
		" 2\\n   continue\\n  if lit:\\n   parts.append(bytes(lit))\\n   lit.clear()\\n  j = i + 1\\n  flags = ",
		"''\\n  while j < n and raw[j] in b'-+ #0':\\n   c = chr(raw[j])\\n   if c not in flags:\\n    flags ",
		"+= c\\n   j += 1\\n  width = None\\n  if j < n and raw[j] == 42:\\n   width = '*'\\n   j += 1\\n  else",
		":\\n   ws = j\\n   while j < n and 48 <= raw[j] <= 57:\\n    j += 1\\n   if j > ws:\\n    width = int",
		"(raw[ws:j])\\n  prec = None\\n  if j < n and raw[j] == 46:\\n   j += 1\\n   if j < n and raw[j] == 4",
		"2:\\n    prec = '*'\\n    j += 1\\n   else:\\n    ps = j\\n    while j < n and 48 <= raw[j] <= 57:\\n ",
		"    j += 1\\n    prec = int(raw[ps:j]) if j > ps else 0\\n  length = ''\\n  if j + 1 < n and raw[j:",
		"j + 2] in (b'hh', b'll'):\\n   length = raw[j:j + 2].decode('ascii')\\n   j += 2\\n  elif j < n and",
		" raw[j] in b'hlLzjt':\\n   length = chr(raw[j])\\n   j += 1\\n  if j >= n:\\n   parts.append(('__tru",
		"nc__', '', '', None, None))\\n   break\\n  spec = chr(raw[j])\\n  parts.append((spec, length, flags",
		", width, prec))\\n  i = j + 1\\n if lit:\\n  parts.append(bytes(lit))\\n return tuple(parts)\\ndef fo",
		"rmat_parsed(parsed, args, read_cstr, mlong=64, on_error=None):\\n if on_error is None:\\n  on_erro",
		"r = _default_on_error\\n out = bytearray()\\n ai = 0\\n nargs = len(args)\\n for item in parsed:\\n  ",
		"if isinstance(item, bytes):\\n   out.extend(item)\\n   continue\\n  spec, length, flags, width, pre",
		"c = item\\n  if spec == '__trunc__':\\n   on_error('truncated format string')\\n   return bytes(out",
		")\\n  if width == '*':\\n   if ai >= nargs:\\n    on_error(f'missing printf width argument for %{sp",
		"ec}')\\n    return bytes(out)\\n   w = int(args[ai])\\n   ai += 1\\n   if w < 0:\\n    if '-' not in ",
		"flags:\\n     flags = flags + '-'\\n    w = -w\\n   width = w\\n  if prec == '*':\\n   if ai >= nargs",
		":\\n    on_error(f'missing printf precision argument for %{spec}')\\n    return bytes(out)\\n   pr ",
		"= int(args[ai])\\n   ai += 1\\n   prec = None if pr < 0 else pr\\n  if ai >= nargs:\\n   on_error(f'",
		"missing printf argument for %{spec}')\\n   return bytes(out)\\n  arg = args[ai]\\n  ai += 1\\n  if s",
		"pec in ('d', 'i'):\\n   if length == 'hh':\\n    bits = 8\\n   elif length == 'h':\\n    bits = 16\\n",
		"   elif length in ('ll', 'j'):\\n    bits = 64\\n   elif length in ('l', 'z', 't'):\\n    bits = ml",
		"ong\\n   else:\\n    bits = 32\\n   mask = (1 << bits) - 1\\n   v = int(arg) & mask\\n   sign_bit = 1",
		" << bits - 1\\n   if v >= sign_bit:\\n    v -= 1 << bits\\n   if v < 0:\\n    prefix = '-'\\n    av =",
		" -v\\n   elif '+' in flags:\\n    prefix = '+'\\n    av = v\\n   elif ' ' in flags:\\n    prefix = ' ",
		"'\\n    av = v\\n   else:\\n    prefix = ''\\n    av = v\\n   if av == 0 and prec == 0:\\n    body = '",
		"'\\n   else:\\n    body = str(av)\\n    if prec is not None and len(body) < prec:\\n     body = '0' ",
		"* (prec - len(body)) + body\\n   out.extend(_pad_num_parts(prefix, body, flags, width, allow_zero",
		"=prec is None))\\n  elif spec in ('u', 'x', 'X', 'o'):\\n   if length == 'hh':\\n    bits = 8\\n   e",
		"lif length == 'h':\\n    bits = 16\\n   elif length in ('ll', 'j'):\\n    bits = 64\\n   elif length",
		" in ('l', 'z', 't'):\\n    bits = mlong\\n   else:\\n    bits = 32\\n   v = int(arg) & (1 << bits) -",
		" 1\\n   if v == 0 and prec == 0:\\n    body = '0' if spec == 'o' and '#' in flags else ''\\n    pre",
		"fix = ''\\n   else:\\n    if spec == 'u':\\n     body = str(v)\\n     prefix = ''\\n    elif spec == ",
		"'o':\\n     body = format(v, 'o')\\n     prefix = ''\\n     if prec is not None and len(body) < pre",
		"c:\\n      body = '0' * (prec - len(body)) + body\\n     if '#' in flags and (not body or body[0] ",
		"!= '0'):\\n      body = '0' + body\\n    else:\\n     body = format(v, 'x' if spec == 'x' else 'X')",
		"\\n     if prec is not None and len(body) < prec:\\n      body = '0' * (prec - len(body)) + body\\n",
		"     prefix = ('0x' if spec == 'x' else '0X') if '#' in flags and v != 0 else ''\\n    if spec ==",
		" 'u' and prec is not None and (len(body) < prec):\\n     body = '0' * (prec - len(body)) + body\\n",
		"   out.extend(_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))\\n  elif spec ",
		"== 'c':\\n   out.extend(_pad_raw(bytes([int(arg) & 255]), flags, width))\\n  elif spec == 's':\\n  ",
		" if isinstance(arg, bytes):\\n    data = arg\\n   elif isinstance(arg, str):\\n    data = arg.encod",
		"e('latin1')\\n   elif arg == 0 or arg is None:\\n    data = b'(null)' if prec is None or prec >= 6",
		" else b''\\n   else:\\n    data = read_cstr(arg)\\n   if prec is not None:\\n    data = data[:prec]\\",
		"n   out.extend(_pad_raw(data, flags, width))\\n  elif spec == 'p':\\n   iv = 0 if arg is None else",
		" int(arg)\\n   if iv == 0:\\n    data = b'(nil)'\\n   else:\\n    data = f'0x{iv & 18446744073709551",
		"615:x}'.encode('ascii')\\n   out.extend(_pad_raw(data, flags, width))\\n  elif spec in ('f', 'F', ",
		"'e', 'E', 'g', 'G', 'a', 'A'):\\n   x = float(arg)\\n   upper = spec in ('F', 'E', 'G', 'A')\\n   i",
		"s_special = False\\n   if x != x:\\n    body = 'NAN' if upper else 'nan'\\n    neg = False\\n    is_",
		"special = True\\n   elif math.isinf(x):\\n    body = 'INF' if upper else 'inf'\\n    neg = x < 0\\n ",
		"   is_special = True\\n   else:\\n    neg = x < 0 or (x == 0.0 and math.copysign(1.0, x) < 0)\\n   ",
		" ax = -x if neg else x\\n    if spec in ('a', 'A'):\\n     body = _hex_float(ax, -1 if prec is Non",
		"e else prec, '#' in flags)\\n    else:\\n     p = 6 if prec is None else prec\\n     alt = '#' if '",
		"#' in flags else ''\\n     if spec in ('f', 'F'):\\n      body = format(ax, f'{alt}.{p}f')\\n     e",
		"lif spec in ('e', 'E'):\\n      body = format(ax, f'{alt}.{p}e')\\n     else:\\n      gp = 1 if p =",
		"= 0 else p\\n      body = format(ax, f'{alt}.{gp}g')\\n    if upper:\\n     body = body.upper()\\n  ",
		" if neg:\\n    prefix = '-'\\n   elif '+' in flags:\\n    prefix = '+'\\n   elif ' ' in flags:\\n    ",
		"prefix = ' '\\n   else:\\n    prefix = ''\\n   if spec in ('a', 'A') and (not is_special):\\n    pre",
		"fix = prefix + body[:2]\\n    body = body[2:]\\n   out.extend(_pad_num_parts(prefix, body, flags, ",
		"width, allow_zero=not is_special))\\n  else:\\n   on_error(f'unsupported format %{spec}')\\n   retu",
		"rn bytes(out)\\n return bytes(out)\\ndef format_c(fmt, args, read_cstr, mlong=64, on_error=None):\\",
		"n if isinstance(fmt, bytes):\\n  raw = fmt\\n elif isinstance(fmt, str):\\n  raw = fmt.encode('lati",
		"n1')\\n else:\\n  raw = read_cstr(fmt)\\n parsed = _FMT_CACHE.get(raw)\\n if parsed is None:\\n  pars",
		"ed = parse_fmt(raw)\\n  if len(_FMT_CACHE) >= _FMT_CACHE_MAX:\\n   _FMT_CACHE.clear()\\n  _FMT_CACH",
		"E[raw] = parsed\\n return format_parsed(parsed, args, read_cstr, mlong=mlong, on_error=on_error)\\",
		"nclass FileObj:\\n __slots__ = ('kind', 'fh', 'eof', 'err', 'pushback')\\n def __init__(self, kind",
		", fh=None):\\n  self.kind = kind\\n  self.fh = fh\\n  self.eof = False\\n  self.err = False\\n  self.",
		"pushback = []\\nclass Stdio:\\n def __init__(self, read_cstr, read_bytes, write_bytes, *, on_error",
		"=None, set_errno=None, mlong=64, line_buffered=None, capture=False, stdin_bytes=b'', stdin_strea",
		"m=None):\\n  self._read_cstr = read_cstr\\n  self._read_bytes = read_bytes\\n  self._write_bytes = ",
		"write_bytes\\n  self._on_error = on_error if on_error is not None else _default_on_error\\n  self.",
		"_set_errno = set_errno if set_errno is not None else _default_set_errno\\n  self.mlong = 32 if ml",
		"ong == 32 else 64\\n  self._capture = bool(capture)\\n  self._lb = _detect_line_buffered() if line",
		"_buffered is None else bool(line_buffered)\\n  self._bs = BUF_SIZE if self._capture else _detect_",
		"block_size()\\n  self._out = bytearray()\\n  self.out_captured = bytearray()\\n  self.err_captured ",
		"= bytearray()\\n  self._in_buf = bytes(stdin_bytes) if stdin_bytes else b''\\n  self._in_pos = 0\\n",
		"  self._in_len = len(self._in_buf)\\n  self._stdin_stream = stdin_stream\\n  self.cstdin = 1\\n  se",
		"lf.stdout = 2\\n  self.stderr = 3\\n  self._files = {1: FileObj('in'), 2: FileObj('out'), 3: FileO",
		"bj('err')}\\n  self._next_fid = 4\\n def set_line_buffered(self, on=True):\\n  self._lb = bool(on)\\",
		"n def reset_streams(self, *, stdin_bytes=b'', stdin_stream=None, capture=None, line_buffered=Non",
		"e):\\n  self.close_files()\\n  self._out.clear()\\n  self.out_captured.clear()\\n  self.err_captured",
		".clear()\\n  self._in_buf = bytes(stdin_bytes) if stdin_bytes else b''\\n  self._in_pos = 0\\n  sel",
		"f._in_len = len(self._in_buf)\\n  self._stdin_stream = stdin_stream\\n  if capture is not None:\\n ",
		"  self._capture = bool(capture)\\n  if line_buffered is not None:\\n   self._lb = bool(line_buffer",
		"ed)\\n  elif not self._capture:\\n   self._lb = _detect_line_buffered()\\n  self._bs = BUF_SIZE if ",
		"self._capture else _detect_block_size()\\n  self._files = {1: FileObj('in'), 2: FileObj('out'), 3",
		": FileObj('err')}\\n  self._next_fid = 4\\n def setvbuf(self, f, buf, mode, size):\\n  mode = int(m",
		"ode)\\n  if mode not in (_IOFBF, _IOLBF, _IONBF):\\n   return -1\\n  fo = self._fobj(f)\\n  if fo is",
		" None:\\n   return -1\\n  if f == 2 or fo.kind == 'out':\\n   self.flush_out()\\n   if mode == _IONB",
		"F:\\n    self._lb, self._bs = (False, 1)\\n   else:\\n    self._lb = mode == _IOLBF\\n    size = int",
		"(size)\\n    if buf and size > 0:\\n     self._bs = size\\n    elif self._bs <= 1:\\n     self._bs =",
		" BUF_SIZE if self._capture else _detect_block_size()\\n  return 0\\n def setbuf(self, f, buf):\\n  ",
		"return self.setvbuf(f, buf, _IOFBF if buf else _IONBF, BUFSIZ if buf else 0)\\n def setlinebuf(se",
		"lf, f):\\n  return self.setvbuf(f, 0, _IOLBF, 0)\\n def _fobj(self, f):\\n  if isinstance(f, int):\\",
		"n   return self._files.get(f)\\n  if isinstance(f, FileObj):\\n   return f\\n  return None\\n def fl",
		"ush_out(self):\\n  out = self._out\\n  if not out:\\n   return\\n  if self._capture:\\n   self.out_ca",
		"ptured.extend(out)\\n   del out[:]\\n   return\\n  try:\\n   sys.stdout.buffer.write(out)\\n   sys.st",
		"dout.buffer.flush()\\n  except BrokenPipeError:\\n   del out[:]\\n   try:\\n    fd = sys.stdout.file",
		"no()\\n    dn = os.open(os.devnull, os.O_WRONLY)\\n    os.dup2(dn, fd)\\n    os.close(dn)\\n   excep",
		"t Exception:\\n    pass\\n   sys.exit(141)\\n  del out[:]\\n def raw_write(self, fd, data):\\n  if fd",
		" == 1 or fd == 2:\\n   if self._capture:\\n    (self.out_captured if fd == 1 else self.err_capture",
		"d).extend(data)\\n    return len(data)\\n   try:\\n    return os.write((sys.stdout if fd == 1 else ",
		"sys.stderr).fileno(), data)\\n   except BrokenPipeError:\\n    if fd == 1:\\n     del self._out[:]\\",
		"n     sys.exit(141)\\n    return -1\\n  return os.write(fd, data)\\n def raw_read(self, fd, n):\\n  ",
		"if fd != 0:\\n   return os.read(fd, n)\\n  out = bytearray()\\n  pb = self._files[1].pushback\\n  wh",
		"ile pb and len(out) < n:\\n   out.append(pb.pop())\\n  if len(out) < n and self._in_pos < self._in",
		"_len:\\n   take = min(n - len(out), self._in_len - self._in_pos)\\n   out += self._in_buf[self._in",
		"_pos:self._in_pos + take]\\n   self._in_pos += take\\n  if out:\\n   return bytes(out)\\n  if self._",
		"out:\\n   self.flush_out()\\n  stream = self._stdin_stream\\n  if stream is not None:\\n   read1 = g",
		"etattr(stream, 'read1', None)\\n   data = read1(n) if read1 is not None else stream.read(n)\\n   r",
		"eturn bytes(data or b'')\\n  if self._capture:\\n   return b''\\n  return os.read(0, n)\\n def raw_o",
		"pen(self, path, flags, mode):\\n  return os.open(path, flags, mode)\\n def raw_close(self, fd):\\n ",
		" if fd <= 2:\\n   return 0\\n  os.close(fd)\\n  return 0\\n def write_stdout(self, data):\\n  out = s",
		"elf._out\\n  out.extend(data)\\n  if self._lb and 10 in data or len(out) >= self._bs:\\n   self.flu",
		"sh_out()\\n  return len(data)\\n def write_stderr(self, data):\\n  if self._out:\\n   self.flush_out",
		"()\\n  if self._capture:\\n   self.err_captured.extend(data)\\n   return len(data)\\n  try:\\n   sys.",
		"stderr.buffer.write(data)\\n   sys.stderr.buffer.flush()\\n  except BrokenPipeError:\\n   pass\\n  r",
		"eturn len(data)\\n def write_stream(self, dest, data):\\n  if dest == 2:\\n   return self.write_std",
		"out(data)\\n  if dest == 3:\\n   return self.write_stderr(data)\\n  fo = self._fobj(dest)\\n  if fo ",
		"is None:\\n   self._on_error('bad FILE*')\\n   return 0\\n  if fo.kind == 'out':\\n   return self.wr",
		"ite_stdout(data)\\n  if fo.kind == 'err':\\n   return self.write_stderr(data)\\n  if fo.kind == 'fi",
		"le' and fo.fh is not None:\\n   fo.fh.write(data)\\n   return len(data)\\n  self._on_error('bad FIL",
		"E*')\\n  return 0\\n def putchar(self, c):\\n  b = int(c) & 255\\n  out = self._out\\n  out.append(b)",
		"\\n  if self._lb and b == 10 or len(out) >= self._bs:\\n   self.flush_out()\\n  return b\\n def fput",
		"c(self, c, f):\\n  b = int(c) & 255\\n  if f == 2:\\n   out = self._out\\n   out.append(b)\\n   if se",
		"lf._lb and b == 10 or len(out) >= self._bs:\\n    self.flush_out()\\n   return b\\n  self.write_str",
		"eam(f, bytes([b]))\\n  return b\\n def puts(self, s):\\n  data = self._read_cstr(s) + b'\\\\n'\\n  sel",
		"f.write_stdout(data)\\n  return 0\\n def puts_lit(self, data):\\n  self.write_stdout(data)\\n  retur",
		"n 0\\n def fputs(self, s, f):\\n  data = self._read_cstr(s)\\n  self.write_stream(f, data)\\n  retur",
		"n 0\\n def fputs_lit(self, data, f):\\n  self.write_stream(f, data)\\n  return 0\\n def _refill_stdi",
		"n(self):\\n  if self._out:\\n   self.flush_out()\\n  stream = self._stdin_stream\\n  if stream is No",
		"ne:\\n   return False\\n  read1 = getattr(stream, 'read1', None)\\n  buf = read1(BUF_SIZE) if read1",
		" is not None else stream.read(BUF_SIZE)\\n  if not buf:\\n   self._stdin_stream = None\\n   self._i",
		"n_buf = b''\\n   self._in_pos = 0\\n   self._in_len = 0\\n   return False\\n  self._in_buf = buf if ",
		"isinstance(buf, bytes) else bytes(buf)\\n  self._in_pos = 0\\n  self._in_len = len(self._in_buf)\\n",
		"  return True\\n def getchar(self):\\n  pb = self._files[1].pushback\\n  if pb:\\n   return pb.pop()",
		"\\n  pos = self._in_pos\\n  if pos < self._in_len:\\n   c = self._in_buf[pos]\\n   self._in_pos = po",
		"s + 1\\n   return c\\n  if not self._refill_stdin():\\n   self._files[1].eof = True\\n   return -1\\n",
		"  c = self._in_buf[0]\\n  self._in_pos = 1\\n  return c\\n def fgetc(self, f):\\n  if f == 1:\\n   re",
		"turn self.getchar()\\n  fo = self._fobj(f)\\n  if fo is None:\\n   self._on_error('fgetc of bad FIL",
		"E')\\n   return -1\\n  if fo.pushback:\\n   return fo.pushback.pop()\\n  if fo.kind in ('in', 'out')",
		":\\n   c = self.getchar()\\n   if c < 0:\\n    fo.eof = True\\n   return c\\n  if fo.fh is None:\\n   ",
		"self._on_error('fgetc of bad FILE')\\n   return -1\\n  b = fo.fh.read(1)\\n  if not b:\\n   fo.eof =",
		" True\\n   return -1\\n  return b[0]\\n def ungetc(self, c, f):\\n  c = int(c)\\n  if c == -1:\\n   re",
		"turn -1\\n  fo = self._fobj(f)\\n  if fo is None:\\n   return -1\\n  fo.eof = False\\n  fo.pushback.a",
		"ppend(c & 255)\\n  return c & 255\\n def fgets(self, s, size, f):\\n  size = int(size)\\n  if size <",
		"= 0:\\n   return 0\\n  fo = self._fobj(f)\\n  if fo is None:\\n   self._on_error('fgets of bad FILE'",
		")\\n   return 0\\n  lim = size - 1\\n  out = bytearray()\\n  done = False\\n  pb = fo.pushback\\n  whi",
		"le pb and len(out) < lim:\\n   c = pb.pop()\\n   out.append(c)\\n   if c == 10:\\n    done = True\\n ",
		"   break\\n  if not done and len(out) < lim:\\n   if fo.kind == 'in':\\n    while True:\\n     pos, ",
		"ln = (self._in_pos, self._in_len)\\n     if pos >= ln:\\n      if not self._refill_stdin():\\n     ",
		"  fo.eof = True\\n       break\\n      continue\\n     end = pos + (lim - len(out))\\n     if end > ",
		"ln:\\n      end = ln\\n     buf = self._in_buf\\n     i = buf.find(b'\\\\n', pos, end)\\n     if i >= ",
		"0:\\n      out += buf[pos:i + 1]\\n      self._in_pos = i + 1\\n      break\\n     out += buf[pos:en",
		"d]\\n     self._in_pos = end\\n     if len(out) >= lim:\\n      break\\n   elif fo.kind == 'file' an",
		"d fo.fh is not None:\\n    want = lim - len(out)\\n    line = fo.fh.readline(want)\\n    if len(lin",
		"e) < want and (not line.endswith(b'\\\\n')):\\n     fo.eof = True\\n    out += line\\n   else:\\n    w",
		"hile len(out) < lim:\\n     c = self.fgetc(f)\\n     if c < 0:\\n      break\\n     out.append(c)\\n ",
		"    if c == 10:\\n      break\\n  if not out:\\n   return 0\\n  out.append(0)\\n  self._write_bytes(s",
		", bytes(out))\\n  return s\\n def fread(self, ptr, size, nmemb, f):\\n  size, nmemb = (int(size), i",
		"nt(nmemb))\\n  need = size * nmemb\\n  if need <= 0:\\n   return 0\\n  fo = self._fobj(f)\\n  if fo i",
		"s None:\\n   self._on_error('fread of bad FILE')\\n   return 0\\n  out = bytearray()\\n  while fo.pu",
		"shback and len(out) < need:\\n   out.append(fo.pushback.pop())\\n  rem = need - len(out)\\n  if rem",
		" > 0:\\n   if fo.kind in ('in', 'out'):\\n    while rem > 0:\\n     avail = self._in_len - self._in",
		"_pos\\n     if avail > 0:\\n      take = rem if rem < avail else avail\\n      out.extend(self._in_",
		"buf[self._in_pos:self._in_pos + take])\\n      self._in_pos += take\\n      rem -= take\\n     elif",
		" not self._refill_stdin():\\n      fo.eof = True\\n      break\\n   elif fo.fh is not None:\\n    da",
		"ta = fo.fh.read(rem)\\n    if len(data) < rem:\\n     fo.eof = True\\n    out.extend(data)\\n   else",
		":\\n    self._on_error('fread of bad FILE')\\n  if not out:\\n   return 0\\n  self._write_bytes(ptr,",
		" bytes(out))\\n  return len(out) // size if size else 0\\n def fwrite(self, ptr, size, nmemb, f):\\",
		"n  size, nmemb = (int(size), int(nmemb))\\n  need = size * nmemb\\n  if need <= 0:\\n   return 0\\n ",
		" data = self._read_bytes(ptr, need)\\n  self.write_stream(f, data)\\n  return nmemb\\n def fopen(se",
		"lf, path, mode):\\n  p = self._read_cstr(path).decode('latin1')\\n  m = self._read_cstr(mode).deco",
		"de('latin1')\\n  if 'b' not in m:\\n   m += 'b'\\n  try:\\n   fh = open(p, m)\\n  except OSError as e",
		"xc:\\n   self._set_errno(exc.errno or 2)\\n   return 0\\n  fid = self._next_fid\\n  self._next_fid +",
		"= 1\\n  self._files[fid] = FileObj('file', fh)\\n  return fid\\n def fdopen(self, fd, mode):\\n  m =",
		" self._read_cstr(mode).decode('latin1') if not isinstance(mode, str) else mode\\n  if 'b' not in ",
		"m:\\n   m += 'b'\\n  fd = int(fd)\\n  if fd in (0, 1, 2):\\n   return {0: 1, 1: 2, 2: 3}[fd]\\n  try:",
		"\\n   fh = os.fdopen(fd, m)\\n  except OSError as exc:\\n   self._set_errno(exc.errno or 9)\\n   ret",
		"urn 0\\n  fid = self._next_fid\\n  self._next_fid += 1\\n  self._files[fid] = FileObj('file', fh)\\n",
		"  return fid\\n def fclose(self, f):\\n  fo = self._fobj(f)\\n  if fo is not None and fo.fh is not ",
		"None:\\n   fo.fh.close()\\n   fo.fh = None\\n   return 0\\n  if fo is not None and fo.kind == 'out':",
		"\\n   self.flush_out()\\n   return 0\\n  return -1\\n def fflush(self, f):\\n  if f == 0 or f is None",
		":\\n   self.flush_out()\\n   for fo in self._files.values():\\n    if fo.fh is not None:\\n     try:",
		"\\n      fo.fh.flush()\\n     except OSError:\\n      pass\\n   return 0\\n  if f == 2:\\n   self.flus",
		"h_out()\\n   return 0\\n  if f == 3:\\n   if not self._capture:\\n    try:\\n     sys.stderr.buffer.f",
		"lush()\\n    except OSError:\\n     pass\\n   return 0\\n  fo = self._fobj(f)\\n  if fo is not None:\\",
		"n   if fo.kind == 'out':\\n    self.flush_out()\\n   elif fo.fh is not None:\\n    try:\\n     fo.fh",
		".flush()\\n    except OSError as exc:\\n     fo.err = True\\n     self._set_errno(exc.errno or 5)\\n",
		"     return -1\\n   return 0\\n  return -1\\n def fseek(self, f, offset, whence):\\n  fo = self._fob",
		"j(f)\\n  if fo is None or fo.fh is None:\\n   self._set_errno(9)\\n   return -1\\n  try:\\n   fo.fh.s",
		"eek(int(offset), int(whence))\\n   fo.eof = False\\n   fo.pushback.clear()\\n   return 0\\n  except ",
		"OSError as exc:\\n   fo.err = True\\n   self._set_errno(exc.errno or 22)\\n   return -1\\n def ftell",
		"(self, f):\\n  fo = self._fobj(f)\\n  if fo is None or fo.fh is None:\\n   self._set_errno(9)\\n   r",
		"eturn -1\\n  try:\\n   return int(fo.fh.tell()) - len(fo.pushback)\\n  except OSError as exc:\\n   f",
		"o.err = True\\n   self._set_errno(exc.errno or 29)\\n   return -1\\n def rewind(self, f):\\n  fo = s",
		"elf._fobj(f)\\n  if fo is not None and fo.fh is not None:\\n   try:\\n    fo.fh.seek(0, 0)\\n    fo.",
		"eof = False\\n    fo.err = False\\n    fo.pushback.clear()\\n   except OSError:\\n    pass\\n  return",
		" 0\\n def feof(self, f):\\n  fo = self._fobj(f)\\n  return 1 if fo is not None and fo.eof else 0\\n ",
		"def ferror(self, f):\\n  fo = self._fobj(f)\\n  return 1 if fo is not None and fo.err else 0\\n def",
		" clearerr(self, f):\\n  fo = self._fobj(f)\\n  if fo is not None:\\n   fo.eof = False\\n   fo.err = ",
		"False\\n  return 0\\n def format(self, fmt, args):\\n  return format_c(fmt, args, self._read_cstr, ",
		"mlong=self.mlong, on_error=self._on_error)\\n def format_parsed(self, parsed, args):\\n  return fo",
		"rmat_parsed(parsed, args, self._read_cstr, mlong=self.mlong, on_error=self._on_error)\\n def prin",
		"tf(self, fmt, *args):\\n  return self.write_stdout(self.format(fmt, args))\\n def printf_parsed(se",
		"lf, parsed, *args):\\n  return self.write_stdout(self.format_parsed(parsed, args))\\n def fprintf(",
		"self, stream, fmt, *args):\\n  return self.write_stream(stream, self.format(fmt, args))\\n def fpr",
		"intf_parsed(self, stream, parsed, *args):\\n  return self.write_stream(stream, self.format_parsed",
		"(parsed, args))\\n def sprintf(self, dst, fmt, *args):\\n  data = self.format(fmt, args) + b'\\\\x00",
		"'\\n  self._write_bytes(dst, data)\\n  return len(data) - 1\\n def sprintf_parsed(self, dst, parsed",
		", *args):\\n  data = self.format_parsed(parsed, args) + b'\\\\x00'\\n  self._write_bytes(dst, data)\\",
		"n  return len(data) - 1\\n def snprintf(self, dst, n, fmt, *args):\\n  data = self.format(fmt, arg",
		"s)\\n  n = int(n)\\n  if n <= 0:\\n   return len(data)\\n  self._write_bytes(dst, data[:n - 1] + b'\\",
		"\\x00')\\n  return len(data)\\n def _unpack_va(self, fmt, ap):\\n  raw = self._read_cstr(fmt) if isi",
		"nstance(fmt, int) else fmt\\n  parsed = parse_fmt(raw)\\n  args = []\\n  p = int(ap)\\n  for item in",
		" parsed:\\n   if isinstance(item, bytes):\\n    continue\\n   spec, _length, _flags, width, prec = ",
		"item\\n   if spec == '__trunc__':\\n    continue\\n   if width == '*':\\n    args.append(struct.unpa",
		"ck('<q', self._read_bytes(p, 8))[0])\\n    p += 8\\n   if prec == '*':\\n    args.append(struct.unp",
		"ack('<q', self._read_bytes(p, 8))[0])\\n    p += 8\\n   if spec in ('f', 'F', 'e', 'E', 'g', 'G', ",
		"'a', 'A'):\\n    args.append(struct.unpack('<d', self._read_bytes(p, 8))[0])\\n   else:\\n    args.",
		"append(struct.unpack('<q', self._read_bytes(p, 8))[0])\\n   p += 8\\n  return (parsed, args)\\n def",
		" vprintf(self, fmt, ap):\\n  parsed, args = self._unpack_va(fmt, ap)\\n  return self.write_stdout(",
		"self.format_parsed(parsed, args))\\n def vfprintf(self, stream, fmt, ap):\\n  parsed, args = self.",
		"_unpack_va(fmt, ap)\\n  return self.write_stream(stream, self.format_parsed(parsed, args))\\n def ",
		"vsprintf(self, dst, fmt, ap):\\n  parsed, args = self._unpack_va(fmt, ap)\\n  data = self.format_p",
		"arsed(parsed, args) + b'\\\\x00'\\n  self._write_bytes(dst, data)\\n  return len(data) - 1\\n def vsn",
		"printf(self, dst, n, fmt, ap):\\n  parsed, args = self._unpack_va(fmt, ap)\\n  data = self.format_",
		"parsed(parsed, args)\\n  n = int(n)\\n  if n <= 0:\\n   return len(data)\\n  self._write_bytes(dst, ",
		"data[:n - 1] + b'\\\\x00')\\n  return len(data)\\n def snprintf_parsed(self, dst, n, parsed, *args):",
		"\\n  data = self.format_parsed(parsed, args)\\n  n = int(n)\\n  if n <= 0:\\n   return len(data)\\n  ",
		"self._write_bytes(dst, data[:n - 1] + b'\\\\x00')\\n  return len(data)\\n def close_files(self):\\n  ",
		"self.flush_out()\\n  for fo in self._files.values():\\n   if fo.fh is not None:\\n    try:\\n     fo",
		".fh.close()\\n    except Exception:\\n     pass\\n    fo.fh = None\\n\"\n",
		0
	};
	int i;
	for (i = 0; src[i]; i++)
		fputs(src[i], stdout);
}
/* libpy/libc.py (20589 B) sha256:a7d3b3cb1419a542 */
static void emit_libpy_libc(void)
{
	static const char *src[] = {
		"_LIBPY_LIBC_SRC = \"import os\\nimport re\\nimport struct\\nfrom functools import cmp_to_key\\nclass ",
		"LongJmp(Exception):\\n __slots__ = ('buf', 'val')\\n def __init__(self, buf: int, val: int=1):\\n  ",
		"self.buf = int(buf)\\n  self.val = int(val) or 1\\n  super().__init__(f'longjmp({self.buf}, {self.",
		"val})')\\n_FLT_RE = re.compile(b'\\\\\\\\s*([+-]?(?:(?:\\\\\\\\d+\\\\\\\\.?\\\\\\\\d*|\\\\\\\\.\\\\\\\\d+)(?:[eE][+-]?\\\\\\",
		"\\d+)?|0[xX](?:[0-9a-fA-F]+\\\\\\\\.?[0-9a-fA-F]*|\\\\\\\\.[0-9a-fA-F]+)(?:[pP][+-]?\\\\\\\\d+)?|inf(?:inity)",
		"?|nan(?:\\\\\\\\([^)]*\\\\\\\\))?))', re.I)\\nimport time as _time\\nCLOCKS_PER_SEC = 1000000\\n_TM = struc",
		"t.Struct('<9i4xqQ')\\nTM_SIZE = _TM.size\\n_WS = b' \\\\t\\\\n\\\\x0b\\\\x0c\\\\r'\\nclass Libc:\\n def __init",
		"__(self, stdio, read_cstr, read_bytes, write_bytes, alloc_static, malloc, exit_noflush, *, mlong",
		"=64, set_errno=None):\\n  self.stdio = stdio\\n  self._rc = read_cstr\\n  self._rb = read_bytes\\n  ",
		"self._wb = write_bytes\\n  self._alloc_static = alloc_static\\n  self._malloc = malloc\\n  self._ex",
		"it_noflush = exit_noflush\\n  self.mlong = 32 if mlong == 32 else 64\\n  self._set_errno = set_err",
		"no if set_errno is not None else lambda e: None\\n  self._tm_buf = 0\\n  self._asc_buf = 0\\n  self",
		"._zones = {}\\n  self._tok = 0\\n  self._errno_ptr = 0\\n  self._env_cache = {}\\n def _err(self, ex",
		"c):\\n  self._set_errno(getattr(exc, 'errno', None) or 5)\\n  return -1\\n def _wint(self, p, val, ",
		"size, signed):\\n  fmt = {1: 'b', 2: 'h', 4: 'i', 8: 'q'}[size]\\n  if not signed:\\n   fmt = fmt.u",
		"pper()\\n  bits = size * 8\\n  val = int(val) & (1 << bits) - 1\\n  if signed and val >> bits - 1:\\",
		"n   val -= 1 << bits\\n  self._wb(p, struct.pack('<' + fmt, val))\\n def _rint(self, p, size, sign",
		"ed):\\n  fmt = {1: 'b', 2: 'h', 4: 'i', 8: 'q'}[size]\\n  return struct.unpack('<' + (fmt if signe",
		"d else fmt.upper()), self._rb(p, size))[0]\\n def _vscan(self, getc, ungetc, fmt, ptrs):\\n  f = f",
		"mt\\n  nf = len(f)\\n  fi = 0\\n  ai = 0\\n  assigned = 0\\n  consumed = 0\\n  convs = 0\\n  peek = [No",
		"ne]\\n  def get():\\n   nonlocal consumed\\n   if peek[0] is not None:\\n    c = peek[0]\\n    peek[0",
		"] = None\\n   else:\\n    c = getc()\\n   if c >= 0:\\n    consumed += 1\\n   return c\\n  def unget(c",
		"):\\n   nonlocal consumed\\n   if c >= 0:\\n    peek[0] = c\\n    consumed -= 1\\n  def skip_ws():\\n ",
		"  c = get()\\n   while c >= 0 and c in _WS:\\n    c = get()\\n   unget(c)\\n   return c\\n  def done(",
		"failed_input):\\n   if peek[0] is not None:\\n    ungetc(peek[0])\\n   if failed_input and convs ==",
		" 0:\\n    return -1\\n   return assigned\\n  while fi < nf:\\n   ch = f[fi]\\n   if ch in _WS:\\n    w",
		"hile fi < nf and f[fi] in _WS:\\n     fi += 1\\n    skip_ws()\\n    continue\\n   if ch != 37:\\n    ",
		"c = get()\\n    if c < 0:\\n     return done(True)\\n    if c != ch:\\n     unget(c)\\n     return do",
		"ne(False)\\n    fi += 1\\n    continue\\n   fi += 1\\n   if fi < nf and f[fi] == 37:\\n    c = skip_w",
		"s()\\n    c = get()\\n    if c != 37:\\n     unget(c)\\n     return done(c < 0)\\n    fi += 1\\n    co",
		"ntinue\\n   suppress = False\\n   if fi < nf and f[fi] == 42:\\n    suppress = True\\n    fi += 1\\n ",
		"  width = 0\\n   while fi < nf and 48 <= f[fi] <= 57:\\n    width = width * 10 + f[fi] - 48\\n    f",
		"i += 1\\n   length = b''\\n   if f[fi:fi + 2] in (b'hh', b'll'):\\n    length = f[fi:fi + 2]\\n    f",
		"i += 2\\n   elif fi < nf and f[fi] in b'hlLjzt':\\n    length = f[fi:fi + 1]\\n    fi += 1\\n   if f",
		"i >= nf:\\n    return done(False)\\n   conv = f[fi]\\n   fi += 1\\n   def dst():\\n    nonlocal ai\\n ",
		"   p = ptrs[ai] if ai < len(ptrs) else 0\\n    ai += 1\\n    return p\\n   if conv == 110:\\n    if ",
		"not suppress:\\n     self._store_int(dst(), consumed, length, True)\\n    continue\\n   if conv in ",
		"b'diouxXp':\\n    c = skip_ws()\\n    if c < 0:\\n     return done(True)\\n    lim = width or 1 << 3",
		"0\\n    s = bytearray()\\n    c = get()\\n    if c in (43, 45) and len(s) < lim:\\n     s.append(c)\\",
		"n     c = get()\\n    base = {100: 10, 117: 10, 111: 8, 120: 16, 88: 16, 112: 16, 105: 0}[conv]\\n",
		"    if base in (0, 16) and c == 48 and (len(s) < lim):\\n     s.append(c)\\n     c = get()\\n     i",
		"f c in (120, 88) and len(s) < lim:\\n      s.append(c)\\n      c = get()\\n      base = 16\\n     el",
		"if base == 0:\\n      base = 8\\n    if base == 0:\\n     base = 10\\n    digs = b'01234567' if base",
		" == 8 else b'0123456789abcdefABCDEF' if base == 16 else b'0123456789'\\n    while c >= 0 and c in",
		" digs and (len(s) < lim):\\n     s.append(c)\\n     c = get()\\n    unget(c)\\n    body = bytes(s).l",
		"strip(b'+-')\\n    if body[:2].lower() == b'0x':\\n     body = body[2:]\\n    if not body and (not ",
		"bytes(s).lstrip(b'+-').startswith(b'0')):\\n     return done(False)\\n    v = int(body or b'0', ba",
		"se)\\n    if s[:1] == b'-':\\n     v = -v\\n    convs += 1\\n    if not suppress:\\n     if conv == 1",
		"12:\\n      self._wint(dst(), v, 8, False)\\n     else:\\n      self._store_int(dst(), v, length, c",
		"onv in b'di')\\n     assigned += 1\\n    continue\\n   if conv in b'eEfFgGaA':\\n    c = skip_ws()\\n",
		"    if c < 0:\\n     return done(True)\\n    lim = width or 1 << 30\\n    s = bytearray()\\n    c = ",
		"get()\\n    if c in (43, 45):\\n     s.append(c)\\n     c = get()\\n    word = bytearray()\\n    whil",
		"e c >= 0 and (65 <= c <= 90 or 97 <= c <= 122) and (len(word) < 8) and (not 48 <= c <= 57):\\n   ",
		"  if not word and c in b'eE':\\n      break\\n     word.append(c)\\n     c = get()\\n    lw = bytes(",
		"word).lower()\\n    if lw:\\n     if lw.startswith(b'inf') or lw.startswith(b'nan'):\\n      unget(",
		"c)\\n      v = float(bytes(s) + lw[:3])\\n     else:\\n      unget(c)\\n      return done(False)\\n  ",
		"  else:\\n     seen = False\\n     while c >= 0 and 48 <= c <= 57 and (len(s) < lim):\\n      s.app",
		"end(c)\\n      c = get()\\n      seen = True\\n     if c == 46 and len(s) < lim:\\n      s.append(c)",
		"\\n      c = get()\\n      while c >= 0 and 48 <= c <= 57 and (len(s) < lim):\\n       s.append(c)\\",
		"n       c = get()\\n       seen = True\\n     if seen and c in (101, 69) and (len(s) < lim):\\n    ",
		"  s.append(c)\\n      c = get()\\n      if c in (43, 45):\\n       s.append(c)\\n       c = get()\\n ",
		"     while c >= 0 and 48 <= c <= 57 and (len(s) < lim):\\n       s.append(c)\\n       c = get()\\n ",
		"    unget(c)\\n     if not seen:\\n      return done(False)\\n     t = bytes(s)\\n     if t[-1:] in ",
		"(b'e', b'E', b'+', b'-') and len(t) > 1:\\n      t = t.rstrip(b'+-').rstrip(b'eE')\\n     v = floa",
		"t(t)\\n    convs += 1\\n    if not suppress:\\n     p = dst()\\n     if length in (b'l', b'L'):\\n   ",
		"   self._wb(p, struct.pack('<d', v))\\n     else:\\n      self._wb(p, struct.pack('<f', v))\\n     ",
		"assigned += 1\\n    continue\\n   if conv == 115:\\n    c = skip_ws()\\n    if c < 0:\\n     return d",
		"one(True)\\n    lim = width or 1 << 30\\n    s = bytearray()\\n    c = get()\\n    while c >= 0 and ",
		"c not in _WS and (len(s) < lim):\\n     s.append(c)\\n     c = get()\\n    unget(c)\\n    convs += 1",
		"\\n    if not suppress:\\n     self._wb(dst(), bytes(s) + b'\\\\x00')\\n     assigned += 1\\n    conti",
		"nue\\n   if conv == 99:\\n    n = width or 1\\n    s = bytearray()\\n    while len(s) < n:\\n     c =",
		" get()\\n     if c < 0:\\n      break\\n     s.append(c)\\n    if not s:\\n     return done(True)\\n  ",
		"  convs += 1\\n    if not suppress:\\n     self._wb(dst(), bytes(s))\\n     assigned += 1\\n    cont",
		"inue\\n   if conv == 91:\\n    neg = False\\n    if fi < nf and f[fi] == 94:\\n     neg = True\\n    ",
		" fi += 1\\n    members = set()\\n    first = True\\n    while fi < nf and (first or f[fi] != 93):\\n",
		"     a = f[fi]\\n     if fi + 2 < nf and f[fi + 1] == 45 and (f[fi + 2] != 93):\\n      members.up",
		"date(range(a, f[fi + 2] + 1))\\n      fi += 3\\n     else:\\n      members.add(a)\\n      fi += 1\\n ",
		"    first = False\\n    fi += 1\\n    lim = width or 1 << 30\\n    s = bytearray()\\n    c = get()\\n",
		"    while c >= 0 and (c in members) != neg and (len(s) < lim):\\n     s.append(c)\\n     c = get()",
		"\\n    unget(c)\\n    if not s:\\n     return done(c < 0)\\n    convs += 1\\n    if not suppress:\\n  ",
		"   self._wb(dst(), bytes(s) + b'\\\\x00')\\n     assigned += 1\\n    continue\\n   return done(False)",
		"\\n  return done(False)\\n def _store_int(self, p, v, length, signed):\\n  if length == b'hh':\\n   ",
		"size = 1\\n  elif length == b'h':\\n   size = 2\\n  elif length in (b'l', b'z', b't', b'j'):\\n   si",
		"ze = 8 if self.mlong == 64 or length in (b'j', b'z', b't') else 4\\n  elif length in (b'll', b'L'",
		"):\\n   size = 8\\n  else:\\n   size = 4\\n  self._wint(p, v, size, signed)\\n def _fmt_bytes(self, f",
		"mt):\\n  if isinstance(fmt, (bytes, bytearray)):\\n   return bytes(fmt)\\n  if isinstance(fmt, str)",
		":\\n   return fmt.encode('latin1')\\n  return self._rc(fmt)\\n def fscanf(self, f, fmt, *ptrs):\\n  ",
		"st = self.stdio\\n  return self._vscan(lambda: st.fgetc(f), lambda c: st.ungetc(c, f), self._fmt_",
		"bytes(fmt), ptrs)\\n def scanf(self, fmt, *ptrs):\\n  return self.fscanf(1, fmt, *ptrs)\\n def ssca",
		"nf(self, src, fmt, *ptrs):\\n  data = self._rc(src)\\n  pos = [0]\\n  def getc():\\n   i = pos[0]\\n ",
		"  if i >= len(data):\\n    return -1\\n   pos[0] = i + 1\\n   return data[i]\\n  def ungetc(c):\\n   ",
		"pos[0] -= 1\\n  return self._vscan(getc, ungetc, self._fmt_bytes(fmt), ptrs)\\n def gets(self, s):",
		"\\n  st = self.stdio\\n  out = bytearray()\\n  c = st.fgetc(1)\\n  if c < 0:\\n   return 0\\n  while c",
		" >= 0 and c != 10:\\n   out.append(c)\\n   c = st.fgetc(1)\\n  self._wb(s, bytes(out) + b'\\\\x00')\\n",
		"  return s\\n def time(self, tloc=0):\\n  t = int(_time.time())\\n  if tloc:\\n   self._wint(tloc, t",
		", 8, True)\\n  return t\\n def clock(self):\\n  return int(_time.process_time() * CLOCKS_PER_SEC)\\n",
		" def difftime(self, a, b):\\n  return float(int(a) - int(b))\\n def _zone(self, name):\\n  p = self",
		"._zones.get(name)\\n  if p is None:\\n   b = name.encode('latin1', 'replace') + b'\\\\x00'\\n   p = s",
		"elf._alloc_static(len(b))\\n   self._wb(p, b)\\n   self._zones[name] = p\\n  return p\\n def _put_tm",
		"(self, p, st):\\n  wday = (st.tm_wday + 1) % 7\\n  self._wb(p, _TM.pack(st.tm_sec, st.tm_min, st.t",
		"m_hour, st.tm_mday, st.tm_mon - 1, st.tm_year - 1900, wday, st.tm_yday - 1, max(st.tm_isdst, 0),",
		" int(getattr(st, 'tm_gmtoff', 0) or 0), self._zone(getattr(st, 'tm_zone', '') or '')))\\n  return",
		" p\\n def _get_tm(self, p):\\n  v = _TM.unpack(self._rb(p, TM_SIZE))\\n  return v\\n def _tm_static(",
		"self):\\n  if not self._tm_buf:\\n   self._tm_buf = self._alloc_static(TM_SIZE)\\n  return self._tm",
		"_buf\\n def localtime(self, timep):\\n  return self._put_tm(self._tm_static(), _time.localtime(sel",
		"f._rint(timep, 8, True)))\\n def gmtime(self, timep):\\n  return self._put_tm(self._tm_static(), _",
		"time.gmtime(self._rint(timep, 8, True)))\\n def localtime_r(self, timep, res):\\n  return self._pu",
		"t_tm(res, _time.localtime(self._rint(timep, 8, True)))\\n def gmtime_r(self, timep, res):\\n  retu",
		"rn self._put_tm(res, _time.gmtime(self._rint(timep, 8, True)))\\n def mktime(self, tmp):\\n  sec, ",
		"mn, hr, mday, mon, year, _w, _y, isdst, _g, _z = self._get_tm(tmp)\\n  try:\\n   t = int(_time.mkt",
		"ime((year + 1900, mon + 1, mday, hr, mn, sec, 0, 0, isdst if isdst >= 0 else -1)))\\n  except (Ov",
		"erflowError, ValueError):\\n   return -1\\n  self._put_tm(tmp, _time.localtime(t))\\n  return t\\n d",
		"ef _struct_time(self, tmp):\\n  sec, mn, hr, mday, mon, year, wday, yday, isdst, _g, _z = self._g",
		"et_tm(tmp)\\n  return _time.struct_time((year + 1900, mon + 1, mday, hr, mn, sec, (wday - 1) % 7,",
		" yday + 1, isdst))\\n def asctime(self, tmp):\\n  sec, mn, hr, mday, mon, year, wday, _y, _d, _g, ",
		"_z = self._get_tm(tmp)\\n  days = 'SunMonTueWedThuFriSat'\\n  months = 'JanFebMarAprMayJunJulAugSe",
		"pOctNovDec'\\n  s = '%.3s %.3s%3d %.2d:%.2d:%.2d %d\\\\n' % (days[3 * (wday % 7):], months[3 * (mon",
		" % 12):], mday, hr, mn, sec, year + 1900)\\n  if not self._asc_buf:\\n   self._asc_buf = self._all",
		"oc_static(64)\\n  self._wb(self._asc_buf, s.encode('latin1') + b'\\\\x00')\\n  return self._asc_buf\\",
		"n def ctime(self, timep):\\n  return self.asctime(self.localtime(timep))\\n def strftime(self, s, ",
		"maxsize, fmt, tmp):\\n  try:\\n   out = _time.strftime(self._rc(fmt).decode('latin1'), self._struc",
		"t_time(tmp)).encode('latin1', 'replace')\\n  except ValueError:\\n   return 0\\n  if len(out) + 1 >",
		" int(maxsize):\\n   return 0\\n  self._wb(s, out + b'\\\\x00')\\n  return len(out)\\n def gettimeofday",
		"(self, tv, tz=0):\\n  t = _time.time()\\n  if tv:\\n   sec = int(t)\\n   self._wb(tv, struct.pack('<",
		"qq', sec, int((t - sec) * 1000000)))\\n  return 0\\n def clock_gettime(self, clk, tp):\\n  t = _tim",
		"e.monotonic() if int(clk) == 1 else _time.time()\\n  sec = int(t)\\n  self._wb(tp, struct.pack('<q",
		"q', sec, int((t - sec) * 1000000000.0)))\\n  return 0\\n def write(self, fd, buf, n):\\n  n = int(n",
		")\\n  if n <= 0:\\n   return 0\\n  return self.stdio.raw_write(int(fd), self._rb(buf, n))\\n def rea",
		"d(self, fd, buf, n):\\n  n = int(n)\\n  if n <= 0:\\n   return 0\\n  try:\\n   data = self.stdio.raw_",
		"read(int(fd), n)\\n  except OSError as e:\\n   return self._err(e)\\n  if data:\\n   self._wb(buf, d",
		"ata)\\n  return len(data)\\n def usleep(self, us):\\n  _time.sleep(max(int(us), 0) / 1000000.0)\\n  ",
		"return 0\\n def sleep(self, s):\\n  _time.sleep(max(int(s), 0))\\n  return 0\\n def nanosleep(self, ",
		"req, rem=0):\\n  sec, nsec = struct.unpack('<qq', self._rb(req, 16))\\n  _time.sleep(max(sec + nse",
		"c / 1000000000.0, 0))\\n  if rem:\\n   self._wb(rem, b'\\\\x00' * 16)\\n  return 0\\n def getpid(self)",
		":\\n  return os.getpid()\\n def getppid(self):\\n  return os.getppid()\\n def getuid(self):\\n  retur",
		"n os.getuid() if hasattr(os, 'getuid') else 0\\n def geteuid(self):\\n  return os.geteuid() if has",
		"attr(os, 'geteuid') else 0\\n def getgid(self):\\n  return os.getgid() if hasattr(os, 'getgid') el",
		"se 0\\n def isatty(self, fd):\\n  try:\\n   return 1 if os.isatty(int(fd)) else 0\\n  except OSError",
		":\\n   return 0\\n def open(self, path, flags, mode=438):\\n  try:\\n   return self.stdio.raw_open(s",
		"elf._rc(path).decode('latin1'), int(flags), int(mode))\\n  except OSError as e:\\n   return self._",
		"err(e)\\n def creat(self, path, mode):\\n  return self.open(path, os.O_WRONLY | os.O_CREAT | os.O_",
		"TRUNC, mode)\\n def close(self, fd):\\n  try:\\n   return self.stdio.raw_close(int(fd))\\n  except O",
		"SError as e:\\n   return self._err(e)\\n def lseek(self, fd, off, whence):\\n  try:\\n   return os.l",
		"seek(int(fd), int(off), int(whence))\\n  except OSError as e:\\n   return self._err(e)\\n def unlin",
		"k(self, path):\\n  try:\\n   os.unlink(self._rc(path).decode('latin1'))\\n   return 0\\n  except OSE",
		"rror as e:\\n   return self._err(e)\\n def access(self, path, mode):\\n  return 0 if os.access(self",
		"._rc(path).decode('latin1'), int(mode)) else -1\\n def _exit(self, code):\\n  self._exit_noflush(i",
		"nt(code) & 255)\\n def system(self, cmd):\\n  if not cmd:\\n   return 1\\n  return os.system(self._r",
		"c(cmd).decode('latin1'))\\n def getcwd(self, buf, size):\\n  cwd = os.getcwd().encode('latin1', 'r",
		"eplace') + b'\\\\x00'\\n  if not buf:\\n   buf = self._malloc(max(len(cwd), int(size)))\\n  elif len(",
		"cwd) > int(size):\\n   self._set_errno(34)\\n   return 0\\n  self._wb(buf, cwd)\\n  return buf\\n def",
		" realpath(self, path, resolved):\\n  try:\\n   p = os.path.realpath(self._rc(path).decode('latin1'",
		"), strict=True)\\n  except (OSError, TypeError):\\n   try:\\n    p = os.path.realpath(self._rc(path",
		").decode('latin1'))\\n    if not os.path.exists(p):\\n     self._set_errno(2)\\n     return 0\\n   e",
		"xcept OSError as e:\\n    return 0 if self._err(e) else 0\\n  b = p.encode('latin1', 'replace') + ",
		"b'\\\\x00'\\n  if not resolved:\\n   resolved = self._malloc(max(len(b), 4096))\\n  self._wb(resolved",
		", b)\\n  return resolved\\n def remove(self, path):\\n  p = self._rc(path).decode('latin1')\\n  try:",
		"\\n   if os.path.isdir(p):\\n    os.rmdir(p)\\n   else:\\n    os.unlink(p)\\n   return 0\\n  except OS",
		"Error as e:\\n   return self._err(e)\\n def fdopen(self, fd, mode):\\n  return self.stdio.fdopen(fd",
		", self._rc(mode).decode('latin1'))\\n def _tok_step(self, p, delim):\\n  if not p:\\n   return (0, ",
		"0)\\n  s = self._rc(p)\\n  d = set(self._rc(delim))\\n  i = 0\\n  while i < len(s) and s[i] in d:\\n ",
		"  i += 1\\n  if i == len(s):\\n   return (0, 0)\\n  j = i\\n  while j < len(s) and s[j] not in d:\\n ",
		"  j += 1\\n  if j < len(s):\\n   self._wb(p + j, b'\\\\x00')\\n   nxt = p + j + 1\\n  else:\\n   nxt = ",
		"0\\n  return (p + i, nxt)\\n def strtok(self, s, delim):\\n  tok, self._tok = self._tok_step(s if s",
		" else self._tok, delim)\\n  return tok\\n def strtok_r(self, s, delim, saveptr):\\n  start = s if s",
		" else self._rint(saveptr, 8, False)\\n  tok, nxt = self._tok_step(start, delim)\\n  self._wint(sav",
		"eptr, nxt, 8, False)\\n  return tok\\n def strcasecmp(self, a, b):\\n  x, y = (self._rc(a).lower(),",
		" self._rc(b).lower())\\n  return (x > y) - (x < y)\\n def strncasecmp(self, a, b, n):\\n  n = int(n",
		")\\n  x, y = (self._rc(a)[:n].lower(), self._rc(b)[:n].lower())\\n  return (x > y) - (x < y)\\n def",
		" strndup(self, s, n):\\n  data = self._rc(s)[:int(n)]\\n  p = self._malloc(len(data) + 1)\\n  if p:",
		"\\n   self._wb(p, data + b'\\\\x00')\\n  return p\\n def errno_location(self):\\n  if not self._errno_",
		"ptr:\\n   p = self._alloc_static(4)\\n   if p:\\n    self._wb(p, b'\\\\x00\\\\x00\\\\x00\\\\x00')\\n   self.",
		"_errno_ptr = p\\n  return self._errno_ptr\\n def set_errno_mem(self, code):\\n  if self._errno_ptr:",
		"\\n   self._wint(self._errno_ptr, int(code), 4, True)\\n def longjmp(self, buf, val=1):\\n  raise L",
		"ongJmp(buf, val)\\n def strtod(self, p, endp=0):\\n  b = self._rc(p)\\n  m = _FLT_RE.match(b)\\n  if",
		" not m:\\n   if endp:\\n    self._wint(endp, p, 8, False)\\n   return 0.0\\n  s = m.group(1).decode(",
		"'latin1')\\n  sl = s.lower()\\n  try:\\n   if sl.startswith(('0x', '+0x', '-0x')):\\n    val = float",
		".fromhex(s)\\n   elif sl.startswith(('nan', '+nan', '-nan')):\\n    val = float('nan')\\n   else:\\n",
		"    val = float(s)\\n  except OverflowError:\\n   self._set_errno(34)\\n   val = float('-inf') if s",
		".startswith('-') else float('inf')\\n  if endp:\\n   self._wint(endp, p + m.end(), 8, False)\\n  re",
		"turn val\\n strtof = strtod\\n strtold = strtod\\n def _parse_int(self, p, endp, base, signed):\\n  ",
		"b = self._rc(p)\\n  n = len(b)\\n  i = 0\\n  while i < n and b[i] in b' \\\\t\\\\n\\\\r\\\\x0b\\\\x0c':\\n   i",
		" += 1\\n  neg = False\\n  if i < n and b[i] in (43, 45):\\n   neg = b[i] == 45\\n   i += 1\\n  base =",
		" int(base)\\n  if base == 0:\\n   if i + 1 < n and b[i] == 48 and (b[i + 1] in (120, 88)):\\n    ba",
		"se = 16\\n    i += 2\\n   elif i < n and b[i] == 48:\\n    base = 8\\n   else:\\n    base = 10\\n  eli",
		"f base == 16 and i + 1 < n and (b[i] == 48) and (b[i + 1] in (120, 88)):\\n   i += 2\\n  start = i",
		"\\n  val = 0\\n  while i < n:\\n   ch = b[i]\\n   if 48 <= ch <= 57:\\n    d = ch - 48\\n   elif 65 <=",
		" ch <= 90:\\n    d = ch - 55\\n   elif 97 <= ch <= 122:\\n    d = ch - 87\\n   else:\\n    break\\n   ",
		"if d >= base:\\n    break\\n   val = val * base + d\\n   i += 1\\n  if i == start:\\n   if endp:\\n   ",
		" self._wint(endp, p, 8, False)\\n   return 0\\n  if endp:\\n   self._wint(endp, p + i, 8, False)\\n ",
		" if neg:\\n   val = -val\\n  if signed:\\n   if val > (1 << 63) - 1:\\n    self._set_errno(34)\\n    ",
		"return (1 << 63) - 1\\n   if val < -(1 << 63):\\n    self._set_errno(34)\\n    return -(1 << 63)\\n ",
		"  return val\\n  return val & 18446744073709551615\\n def strtol(self, p, endp=0, base=10):\\n  ret",
		"urn self._parse_int(p, endp, base, True)\\n strtoll = strtol\\n def strtoul(self, p, endp=0, base=",
		"10):\\n  return self._parse_int(p, endp, base, False)\\n strtoull = strtoul\\n def getenv(self, nam",
		"e_p):\\n  key = self._rc(name_p).decode('latin1')\\n  val = os.environ.get(key)\\n  if val is None:",
		"\\n   return 0\\n  raw = val.encode('utf-8') + b'\\\\x00'\\n  cached = self._env_cache.get(key)\\n  if",
		" cached is not None and cached[1] == raw:\\n   return cached[0]\\n  p = self._malloc(len(raw))\\n  ",
		"if not p:\\n   return 0\\n  self._wb(p, raw)\\n  self._env_cache[key] = (p, raw)\\n  return p\\n def ",
		"qsort(self, base, nmemb, size, cmp_fn):\\n  nmemb = int(nmemb)\\n  size = int(size)\\n  if nmemb <=",
		" 1 or size <= 0:\\n   return\\n  elems = [self._rb(base + i * size, size) for i in range(nmemb)]\\n",
		"  a_buf = self._malloc(size)\\n  b_buf = self._malloc(size)\\n  def _cmp(x, y):\\n   self._wb(a_buf",
		", x)\\n   self._wb(b_buf, y)\\n   return cmp_fn(a_buf, b_buf)\\n  elems.sort(key=cmp_to_key(_cmp))\\",
		"n  for i, e in enumerate(elems):\\n   self._wb(base + i * size, e)\\n def strcpy(self, d, s):\\n  s",
		"elf._wb(d, self._rc(s) + b'\\\\x00')\\n  return d\\n def strncpy(self, d, s, n):\\n  n = int(n)\\n  b ",
		"= self._rc(s)[:n]\\n  self._wb(d, b + b'\\\\x00' * (n - len(b)))\\n  return d\\n def strcat(self, d, ",
		"s):\\n  dl = len(self._rc(d))\\n  self._wb(d + dl, self._rc(s) + b'\\\\x00')\\n  return d\\n def strrc",
		"hr(self, p, c):\\n  b = self._rc(p)\\n  c &= 255\\n  if c == 0:\\n   return p + len(b)\\n  i = b.rfin",
		"d(bytes([c]))\\n  return p + i if i >= 0 else 0\\n def strdup(self, s):\\n  data = self._rc(s)\\n  p",
		" = self._malloc(len(data) + 1)\\n  if p:\\n   self._wb(p, data + b'\\\\x00')\\n  return p\\n def memcm",
		"p(self, a, b, n):\\n  n = int(n)\\n  ba = self._rb(a, n)\\n  bb = self._rb(b, n)\\n  return 0 if ba ",
		"== bb else -1 if ba < bb else 1\\n def memchr(self, p, c, n):\\n  b = self._rb(p, int(n))\\n  i = b",
		".find(bytes([c & 255]))\\n  return p + i if i >= 0 else 0\\n def signal(self, sig, handler):\\n  re",
		"turn 0\\n def sigemptyset(self, s):\\n  return 0\\n def sigaction(self, sig, act, old):\\n  return 0",
		"\\n def sem_init(self, sem, pshared, value):\\n  return 0\\n def sem_wait(self, sem):\\n  return 0\\n",
		" def sem_post(self, sem):\\n  return 0\\n def sem_destroy(self, sem):\\n  return 0\\n def memmove(se",
		"lf, d, s, n):\\n  n = int(n)\\n  if n > 0:\\n   self._wb(d, self._rb(s, n))\\n  return d\\n def strpb",
		"rk(self, s, accept):\\n  b = self._rc(s)\\n  acc = set(self._rc(accept))\\n  for i, ch in enumerate",
		"(b):\\n   if ch in acc:\\n    return s + i\\n  return 0\\n def strerror(self, errnum):\\n  try:\\n   m",
		"sg = os.strerror(int(errnum)).encode('utf-8', 'replace')\\n  except (ValueError, OSError):\\n   ms",
		"g = f'Unknown error {int(errnum)}'.encode('ascii')\\n  buf = getattr(self, '_strerror_buf', 0)\\n ",
		" if not buf:\\n   buf = self._strerror_buf = self._alloc_static(128)\\n  msg = msg[:127]\\n  self._",
		"wb(buf, msg + b'\\\\x00')\\n  return buf\\n def isalnum(self, c):\\n  c = int(c)\\n  return 1 if 0 <= ",
		"c < 128 and chr(c).isalnum() else 0\\n\"\n",
		0
	};
	int i;
	for (i = 0; src[i]; i++)
		fputs(src[i], stdout);
}
/* libpy/libm.py (10020 B) sha256:fdb376883ba28459 */
static void emit_libpy_libm(void)
{
	static const char *src[] = {
		"_LIBPY_LIBM_SRC = \"from __future__ import annotations\\nimport math\\nEDOM = 33\\nERANGE = 34\\n_INF",
		" = math.inf\\n_NAN = math.nan\\n_copysign = math.copysign\\n_isinf = math.isinf\\n_isnan = math.isna",
		"n\\ndef _is_odd_int(y: float) -> bool:\\n if y != y or _isinf(y) or y != math.trunc(y):\\n  return ",
		"False\\n if abs(y) >= 9007199254740992.0:\\n  return False\\n return int(abs(y)) & 1 == 1\\ndef _set",
		"_err(on_errno, code: int) -> None:\\n if on_errno is not None:\\n  on_errno(code)\\ndef sin(x: floa",
		"t, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  return xf\\n if _isinf(xf):\\n  _set",
		"_err(on_errno, EDOM)\\n  return _NAN\\n return math.sin(xf)\\ndef cos(x: float, on_errno=None) -> f",
		"loat:\\n xf = float(x)\\n if xf != xf:\\n  return xf\\n if _isinf(xf):\\n  _set_err(on_errno, EDOM)\\n",
		"  return _NAN\\n return math.cos(xf)\\ndef tan(x: float, on_errno=None) -> float:\\n xf = float(x)\\",
		"n if xf != xf:\\n  return xf\\n if _isinf(xf):\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return",
		" math.tan(xf)\\ndef asin(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  ret",
		"urn xf\\n if xf < -1.0 or xf > 1.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return math.asin",
		"(xf)\\ndef acos(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  return xf\\n ",
		"if xf < -1.0 or xf > 1.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return math.acos(xf)\\ndef",
		" atan(x: float, on_errno=None) -> float:\\n return math.atan(float(x))\\ndef atan2(y: float, x: fl",
		"oat, on_errno=None) -> float:\\n return math.atan2(float(y), float(x))\\ndef sinh(x: float, on_err",
		"no=None) -> float:\\n xf = float(x)\\n if xf != xf or _isinf(xf) or xf == 0.0:\\n  return xf\\n try:",
		"\\n  return math.sinh(xf)\\n except OverflowError:\\n  _set_err(on_errno, ERANGE)\\n  return _copysi",
		"gn(_INF, xf)\\ndef cosh(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  retu",
		"rn xf\\n if _isinf(xf):\\n  return _INF\\n try:\\n  return math.cosh(xf)\\n except OverflowError:\\n  ",
		"_set_err(on_errno, ERANGE)\\n  return _INF\\ndef tanh(x: float, on_errno=None) -> float:\\n return ",
		"math.tanh(float(x))\\ndef exp(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n",
		"  return xf\\n try:\\n  return math.exp(xf)\\n except OverflowError:\\n  _set_err(on_errno, ERANGE)\\",
		"n  return _INF\\ndef exp2(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  re",
		"turn xf\\n fn = getattr(math, 'exp2', None)\\n try:\\n  return fn(xf) if fn is not None else math.p",
		"ow(2.0, xf)\\n except OverflowError:\\n  _set_err(on_errno, ERANGE)\\n  return _INF\\ndef expm1(x: f",
		"loat, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf or xf == 0.0:\\n  return xf\\n try:\\n",
		"  return math.expm1(xf)\\n except OverflowError:\\n  _set_err(on_errno, ERANGE)\\n  return _INF\\nde",
		"f log(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  return xf\\n if xf == ",
		"0.0:\\n  _set_err(on_errno, ERANGE)\\n  return -_INF\\n if xf < 0.0:\\n  _set_err(on_errno, EDOM)\\n ",
		" return _NAN\\n return math.log(xf)\\ndef log10(x: float, on_errno=None) -> float:\\n xf = float(x)",
		"\\n if xf != xf:\\n  return xf\\n if xf == 0.0:\\n  _set_err(on_errno, ERANGE)\\n  return -_INF\\n if ",
		"xf < 0.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return math.log10(xf)\\ndef log2(x: float,",
		" on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf:\\n  return xf\\n if xf == 0.0:\\n  _set_er",
		"r(on_errno, ERANGE)\\n  return -_INF\\n if xf < 0.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n ",
		"return math.log2(xf)\\ndef log1p(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf",
		" or xf == 0.0:\\n  return xf\\n if xf == -1.0:\\n  _set_err(on_errno, ERANGE)\\n  return -_INF\\n if ",
		"xf < -1.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return math.log1p(xf)\\ndef pow(x: float,",
		" y: float, on_errno=None) -> float:\\n af = float(x)\\n bf = float(y)\\n if bf == 0.0 or af == 1.0:",
		"\\n  return 1.0\\n if af != af or bf != bf:\\n  return _NAN\\n if af == -1.0 and _isinf(bf):\\n  retu",
		"rn 1.0\\n if af == 0.0 and bf < 0.0:\\n  if _isinf(bf):\\n   return _INF\\n  _set_err(on_errno, ERAN",
		"GE)\\n  if _copysign(1.0, af) < 0.0 and _is_odd_int(bf):\\n   return -_INF\\n  return _INF\\n try:\\n",
		"  return math.pow(af, bf)\\n except OverflowError:\\n  _set_err(on_errno, ERANGE)\\n  if af < 0.0 a",
		"nd _is_odd_int(bf):\\n   return -_INF\\n  return _INF\\n except ValueError:\\n  _set_err(on_errno, E",
		"DOM)\\n  return _NAN\\ndef sqrt(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf o",
		"r xf == 0.0:\\n  return xf\\n if xf < 0.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return mat",
		"h.sqrt(xf)\\ndef cbrt(x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf or _isinf(",
		"xf) or xf == 0.0:\\n  return xf\\n fn = getattr(math, 'cbrt', None)\\n if fn is not None:\\n  return",
		" fn(xf)\\n return _copysign(abs(xf) ** (1.0 / 3.0), xf)\\ndef hypot(x: float, y: float, on_errno=N",
		"one) -> float:\\n af = float(x)\\n bf = float(y)\\n if _isinf(af) or _isinf(bf):\\n  return _INF\\n i",
		"f af != af or bf != bf:\\n  return _NAN\\n try:\\n  r = math.hypot(af, bf)\\n except OverflowError:\\",
		"n  _set_err(on_errno, ERANGE)\\n  return _INF\\n if _isinf(r):\\n  _set_err(on_errno, ERANGE)\\n ret",
		"urn r\\ndef fabs(x: float, on_errno=None) -> float:\\n return math.fabs(float(x))\\ndef copysign(x:",
		" float, y: float, on_errno=None) -> float:\\n return _copysign(float(x), float(y))\\ndef floor(x: ",
		"float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf or _isinf(xf) or xf == 0.0:\\n  ret",
		"urn xf\\n return float(math.floor(xf))\\ndef ceil(x: float, on_errno=None) -> float:\\n xf = float(",
		"x)\\n if xf != xf or _isinf(xf) or xf == 0.0:\\n  return xf\\n r = float(math.ceil(xf))\\n if r == 0",
		".0 and xf < 0.0:\\n  return -0.0\\n return r\\ndef trunc(x: float, on_errno=None) -> float:\\n xf = ",
		"float(x)\\n if xf != xf or _isinf(xf) or xf == 0.0 or (abs(xf) >= 4503599627370496.0):\\n  return ",
		"xf\\n r = float(math.trunc(xf))\\n if r == 0.0 and xf < 0.0:\\n  return -0.0\\n return r\\ndef round(",
		"x: float, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf or _isinf(xf) or xf == 0.0 or (",
		"abs(xf) >= 4503599627370496.0):\\n  return xf\\n if xf >= 0.0:\\n  return float(math.floor(xf + 0.5",
		"))\\n r = float(math.ceil(xf - 0.5))\\n return -0.0 if r == 0.0 else r\\ndef fmod(x: float, y: floa",
		"t, on_errno=None) -> float:\\n af = float(x)\\n bf = float(y)\\n if af != af or bf != bf:\\n  return",
		" _NAN\\n if _isinf(af) or bf == 0.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n if af == 0.0:\\n",
		"  return af\\n return math.fmod(af, bf)\\ndef remainder(x: float, y: float, on_errno=None) -> floa",
		"t:\\n af = float(x)\\n bf = float(y)\\n if af != af or bf != bf:\\n  return _NAN\\n if _isinf(af) or ",
		"bf == 0.0:\\n  _set_err(on_errno, EDOM)\\n  return _NAN\\n return math.remainder(af, bf)\\ndef ldexp",
		"(x: float, exp_i: int, on_errno=None) -> float:\\n xf = float(x)\\n if xf != xf or _isinf(xf) or x",
		"f == 0.0:\\n  return xf\\n try:\\n  return math.ldexp(xf, int(exp_i))\\n except OverflowError:\\n  _s",
		"et_err(on_errno, ERANGE)\\n  return _copysign(_INF, xf)\\ndef frexp_pair(x: float) -> tuple[float,",
		" int]:\\n xf = float(x)\\n if xf != xf or _isinf(xf) or xf == 0.0:\\n  return (xf, 0)\\n m, e = math",
		".frexp(xf)\\n return (m, int(e))\\ndef modf_pair(x: float) -> tuple[float, float]:\\n xf = float(x)",
		"\\n if xf != xf:\\n  return (xf, xf)\\n if _isinf(xf):\\n  return (_copysign(0.0, xf), xf)\\n return ",
		"math.modf(xf)\\ndef fmin(x: float, y: float, on_errno=None) -> float:\\n a = float(x)\\n b = float(",
		"y)\\n if a != a:\\n  return b\\n if b != b:\\n  return a\\n if a == 0.0 and b == 0.0:\\n  return a if ",
		"_copysign(1.0, a) < 0.0 else b\\n return a if a < b else b\\ndef fmax(x: float, y: float, on_errno",
		"=None) -> float:\\n a = float(x)\\n b = float(y)\\n if a != a:\\n  return b\\n if b != b:\\n  return a",
		"\\n if a == 0.0 and b == 0.0:\\n  return a if _copysign(1.0, a) > 0.0 else b\\n return a if a > b e",
		"lse b\\ndef isnan(x: float) -> int:\\n return 1 if _isnan(float(x)) else 0\\ndef isinf(x: float) ->",
		" int:\\n return 1 if _isinf(float(x)) else 0\\ndef isfinite(x: float) -> int:\\n return 1 if math.i",
		"sfinite(float(x)) else 0\\ndef signbit(x: float) -> int:\\n return 1 if _copysign(1.0, float(x)) <",
		" 0.0 else 0\\nclass Libm:\\n __slots__ = ('_write_f64', '_write_i32', '_on_errno')\\n def __init__(",
		"self, write_f64=None, write_i32=None, on_errno=None):\\n  self._write_f64 = write_f64\\n  self._wr",
		"ite_i32 = write_i32\\n  self._on_errno = on_errno\\n def sin(self, x):\\n  return sin(x, self._on_e",
		"rrno)\\n def cos(self, x):\\n  return cos(x, self._on_errno)\\n def tan(self, x):\\n  return tan(x, ",
		"self._on_errno)\\n def asin(self, x):\\n  return asin(x, self._on_errno)\\n def acos(self, x):\\n  r",
		"eturn acos(x, self._on_errno)\\n def atan(self, x):\\n  return atan(x, self._on_errno)\\n def atan2",
		"(self, y, x):\\n  return atan2(y, x, self._on_errno)\\n def sinh(self, x):\\n  return sinh(x, self.",
		"_on_errno)\\n def cosh(self, x):\\n  return cosh(x, self._on_errno)\\n def tanh(self, x):\\n  return",
		" tanh(x, self._on_errno)\\n def exp(self, x):\\n  return exp(x, self._on_errno)\\n def exp2(self, x",
		"):\\n  return exp2(x, self._on_errno)\\n def expm1(self, x):\\n  return expm1(x, self._on_errno)\\n ",
		"def log(self, x):\\n  return log(x, self._on_errno)\\n def log10(self, x):\\n  return log10(x, self",
		"._on_errno)\\n def log2(self, x):\\n  return log2(x, self._on_errno)\\n def log1p(self, x):\\n  retu",
		"rn log1p(x, self._on_errno)\\n def pow(self, x, y):\\n  return pow(x, y, self._on_errno)\\n def sqr",
		"t(self, x):\\n  return sqrt(x, self._on_errno)\\n def cbrt(self, x):\\n  return cbrt(x, self._on_er",
		"rno)\\n def hypot(self, x, y):\\n  return hypot(x, y, self._on_errno)\\n def fabs(self, x):\\n  retu",
		"rn fabs(x, self._on_errno)\\n def copysign(self, x, y):\\n  return copysign(x, y, self._on_errno)\\",
		"n def floor(self, x):\\n  return floor(x, self._on_errno)\\n def ceil(self, x):\\n  return ceil(x, ",
		"self._on_errno)\\n def trunc(self, x):\\n  return trunc(x, self._on_errno)\\n def round(self, x):\\n",
		"  return round(x, self._on_errno)\\n def fmod(self, x, y):\\n  return fmod(x, y, self._on_errno)\\n",
		" def remainder(self, x, y):\\n  return remainder(x, y, self._on_errno)\\n def ldexp(self, x, e):\\n",
		"  return ldexp(x, e, self._on_errno)\\n def fmin(self, x, y):\\n  return fmin(x, y, self._on_errno",
		")\\n def fmax(self, x, y):\\n  return fmax(x, y, self._on_errno)\\n def isnan(self, x):\\n  return i",
		"snan(x)\\n def isinf(self, x):\\n  return isinf(x)\\n def isfinite(self, x):\\n  return isfinite(x)\\",
		"n def signbit(self, x):\\n  return signbit(x)\\n def modf(self, x, ip: int) -> float:\\n  frac, int",
		"eg = modf_pair(x)\\n  if ip and self._write_f64 is not None:\\n   self._write_f64(ip, integ)\\n  re",
		"turn frac\\n def frexp(self, x, exp_p: int) -> float:\\n  mant, e = frexp_pair(x)\\n  if exp_p and ",
		"self._write_i32 is not None:\\n   self._write_i32(exp_p, e)\\n  return mant\\n\"\n",
		0
	};
	int i;
	for (i = 0; src[i]; i++)
		fputs(src[i], stdout);
}
/* libpy/alloc.py (4597 B) sha256:400690ce3827e700 */
static void emit_libpy_alloc(void)
{
	static const char *src[] = {
		"_LIBPY_ALLOC_SRC = \"from __future__ import annotations\\nimport struct\\n_S_U64 = struct.Struct('<",
		"Q')\\n_PACK_U64 = _S_U64.pack_into\\n_UNPACK_U64 = _S_U64.unpack_from\\ndef _fbin(sz: int) -> int:\\",
		"n if sz < 256:\\n  return (sz >> 4) - 2\\n fl = sz.bit_length() - 1\\n return 14 + (fl - 8 << 3) + ",
		"(sz >> fl - 3 & 7)\\nclass TLSFHeap:\\n __slots__ = ('_get_buf', '_reserve', '_brk', '_bm', '_fb',",
		" '_fs', '_fe', '_live')\\n def __init__(self, get_buf, reserve, brk: int=16, track_live: bool=Fal",
		"se):\\n  self._get_buf = get_buf\\n  self._reserve = reserve\\n  self._brk = brk + 15 & ~15\\n  if s",
		"elf._brk < 16:\\n   self._brk = 16\\n  self._bm = 0\\n  self._fb: dict[int, dict[int, int]] = {}\\n ",
		" self._fs: dict[int, int] = {}\\n  self._fe: dict[int, int] = {}\\n  self._live: dict[int, int] | ",
		"None = {} if track_live else None\\n @property\\n def brk(self) -> int:\\n  return self._brk\\n def ",
		"set_brk(self, brk: int) -> None:\\n  a = brk + 15 & ~15\\n  if a > self._brk:\\n   self._brk = a\\n ",
		"def _fadd(self, blk: int, tot: int) -> None:\\n  self._fs[blk] = tot\\n  self._fe[blk + tot] = blk",
		"\\n  i = _fbin(tot)\\n  b = self._fb.get(i)\\n  if b is None:\\n   self._fb[i] = {blk: 1}\\n  else:\\n",
		"   b[blk] = 1\\n  self._bm |= 1 << i\\n def _fdel(self, blk: int, tot: int) -> None:\\n  del self._",
		"fs[blk]\\n  del self._fe[blk + tot]\\n  i = _fbin(tot)\\n  b = self._fb[i]\\n  del b[blk]\\n  if not ",
		"b:\\n   self._bm &= ~(1 << i)\\n def malloc(self, n: int) -> int:\\n  n = int(n)\\n  if n < 0:\\n   r",
		"eturn 0\\n  tot = (n + 15 & ~15) + 16 if n > 0 else 32\\n  if tot < 256:\\n   si = (tot >> 4) - 2\\n",
		"  else:\\n   fl = tot.bit_length() - 1\\n   si = _fbin(tot + (1 << fl - 3) - 1)\\n  m = self._bm >>",
		" si\\n  if m:\\n   bi = si + (m & -m).bit_length() - 1\\n   b = self._fb[bi]\\n   blk = b.popitem()[",
		"0]\\n   if not b:\\n    self._bm &= ~(1 << bi)\\n   ftot = self._fs.pop(blk)\\n   del self._fe[blk +",
		" ftot]\\n   rem = ftot - tot\\n   if rem >= 32:\\n    self._fadd(blk + tot, rem)\\n    ftot = tot\\n ",
		"  buf = self._get_buf()\\n   _PACK_U64(buf, blk, ftot)\\n   p = blk + 16\\n   if self._live is not ",
		"None:\\n    self._live[p] = n\\n   return p\\n  need = self._brk + tot\\n  if not self._reserve(need",
		"):\\n   return 0\\n  blk = self._brk\\n  buf = self._get_buf()\\n  _PACK_U64(buf, blk, tot)\\n  self.",
		"_brk = need\\n  p = blk + 16\\n  if self._live is not None:\\n   self._live[p] = n\\n  return p\\n de",
		"f calloc(self, nmemb: int, sz: int) -> int:\\n  tot = int(nmemb) * int(sz)\\n  if tot < 0:\\n   ret",
		"urn 0\\n  p = self.malloc(tot)\\n  if p and tot > 0:\\n   buf = self._get_buf()\\n   buf[p:p + tot] ",
		"= bytes(tot)\\n  return p\\n def free(self, p: int) -> None:\\n  if not p:\\n   return\\n  if self._l",
		"ive is not None:\\n   if p not in self._live:\\n    return\\n   del self._live[p]\\n  blk = p - 16\\n",
		"  buf = self._get_buf()\\n  if blk < 0 or blk + 8 > len(buf):\\n   return\\n  tot = _UNPACK_U64(buf",
		", blk)[0]\\n  if tot < 32 or tot & 15:\\n   return\\n  pb = self._fe.get(blk)\\n  if pb is not None:",
		"\\n   pt = self._fs[pb]\\n   self._fdel(pb, pt)\\n   blk = pb\\n   tot += pt\\n  nb = blk + tot\\n  nt",
		" = self._fs.get(nb)\\n  if nt is not None:\\n   self._fdel(nb, nt)\\n   tot += nt\\n  if blk + tot =",
		"= self._brk:\\n   self._brk = blk\\n  else:\\n   self._fadd(blk, tot)\\n def usable_size(self, p: in",
		"t) -> int:\\n  if not p:\\n   return 0\\n  blk = p - 16\\n  buf = self._get_buf()\\n  if blk < 0 or b",
		"lk + 8 > len(buf):\\n   return 0\\n  tot = _UNPACK_U64(buf, blk)[0]\\n  return tot - 16 if tot >= 1",
		"6 else 0\\n def realloc(self, p: int, n: int) -> int:\\n  n = int(n)\\n  if not p:\\n   return self.",
		"malloc(n)\\n  if n <= 0:\\n   self.free(p)\\n   return 0\\n  blk = p - 16\\n  buf = self._get_buf()\\n",
		"  tot = _UNPACK_U64(buf, blk)[0]\\n  need_tot = (n + 15 & ~15) + 16\\n  if need_tot <= tot:\\n   re",
		"m = tot - need_tot\\n   if rem >= 32:\\n    _PACK_U64(buf, blk, need_tot)\\n    split = blk + need_",
		"tot\\n    nb = blk + tot\\n    nt = self._fs.get(nb)\\n    if nt is not None:\\n     self._fdel(nb, ",
		"nt)\\n     rem += nt\\n    if split + rem == self._brk:\\n     self._brk = split\\n    else:\\n     s",
		"elf._fadd(split, rem)\\n   if self._live is not None:\\n    self._live[p] = n\\n   return p\\n  nb =",
		" blk + tot\\n  nt = self._fs.get(nb)\\n  if nt is not None and tot + nt >= need_tot:\\n   self._fde",
		"l(nb, nt)\\n   ntot = tot + nt\\n   rem = ntot - need_tot\\n   if rem >= 32:\\n    self._fadd(blk + ",
		"need_tot, rem)\\n    ntot = need_tot\\n   _PACK_U64(buf, blk, ntot)\\n   if self._live is not None:",
		"\\n    self._live[p] = n\\n   return p\\n  if nb == self._brk:\\n   new_brk = blk + need_tot\\n   if ",
		"self._reserve(new_brk):\\n    buf = self._get_buf()\\n    _PACK_U64(buf, blk, need_tot)\\n    self.",
		"_brk = new_brk\\n    if self._live is not None:\\n     self._live[p] = n\\n    return p\\n  q = self",
		".malloc(n)\\n  if not q:\\n   return 0\\n  buf = self._get_buf()\\n  copy_n = tot - 16\\n  if copy_n ",
		"> n:\\n   copy_n = n\\n  if copy_n > 0:\\n   buf[q:q + copy_n] = buf[p:p + copy_n]\\n  self.free(p)\\",
		"n  return q\\n\"\n",
		0
	};
	int i;
	for (i = 0; src[i]; i++)
		fputs(src[i], stdout);
}
/* END GENERATED CRT */


static int use_libpy;
static int u_stdio, u_libc, u_libm, u_alloc;

/* имя встречается в IR как NAME/ICON -- note_access уже собрал их все в acc
 * (хеш); раньше здесь был strstr по всем строкам на каждое имя: 81 имя x
 * 260 тыс. строк -- секунды в самосборке */
static int ir_has_sym(const char *sym)
{
	char pat[80];
	snprintf(pat, sizeof pat, "_%s", sym);
	return acc_find(pat) >= 0;
}

static void scan_ir_usage(void)
{
	static const char *stdio_syms[] = {
		"printf", "fprintf", "sprintf", "snprintf", "puts", "fputs",
		"putchar", "putc", "fputc", "getchar", "getc", "fgetc", "ungetc",
		"fgets", "fread", "fwrite", "fopen", "fclose", "fflush", "feof",
		"ferror", "clearerr", "fseek", "ftell", "rewind", "setvbuf",
		"setbuf", "setlinebuf", "exit", NULL
	};
	static const char *libc_syms[] = {
		"sscanf", "scanf", "fscanf", "gets", "time", "clock", "difftime",
		"localtime", "gmtime", "localtime_r", "gmtime_r", "mktime",
		"strftime", "asctime", "ctime", "gettimeofday", "clock_gettime",
		"nanosleep", "write", "read", "usleep", "sleep", "getpid",
		"getppid", "getuid", "geteuid", "getgid", "isatty", "open", "creat",
		"close", "lseek", "unlink", "access", "_exit", "system",
		"strtok", "strtok_r", "strcasecmp", "strncasecmp", "strndup", NULL
	};
	static const char *libm_syms[] = {
		"sin", "cos", "tan", "asin", "acos", "atan", "atan2",
		"sinh", "cosh", "tanh", "exp", "exp2", "expm1",
		"log", "log10", "log2", "log1p", "pow", "sqrt", "cbrt",
		"hypot", "fabs", "copysign", "floor", "ceil", "trunc", "round",
		"fmod", "remainder", "ldexp", "frexp", "modf", "fmin", "fmax",
		"isnan", "isinf", "isfinite", "signbit", NULL
	};
	static const char *alloc_syms[] = {
		"malloc", "calloc", "realloc", "free", "strdup", "strndup", NULL
	};
	int i;
	u_stdio = u_libc = u_libm = u_alloc = 0;
	for (i = 0; stdio_syms[i]; i++)
		if (ir_has_sym(stdio_syms[i])) { u_stdio = 1; break; }
	for (i = 0; libc_syms[i]; i++)
		if (ir_has_sym(libc_syms[i])) { u_libc = 1; break; }
	for (i = 0; libm_syms[i]; i++)
		if (ir_has_sym(libm_syms[i])) { u_libm = 1; break; }
	for (i = 0; alloc_syms[i]; i++)
		if (ir_has_sym(alloc_syms[i])) { u_alloc = 1; break; }
	u_alloc = 1; /* стек 256*64 с fallback на _malloc/_free */
	if (u_libc) { u_stdio = 1; u_alloc = 1; }
}

static void emit_runtime(void)
{
	printf("# generated by pcc cc2.python\n");
	printf("import sys as _sys, os as _os\n");
	printf("_sys.setrecursionlimit(100000)   # глубокая рекурсия C-функций\n");
	printf("from math import inf as _inf, nan as _nan, copysign as _copysign\n");
	printf("from struct import Struct, error as _StructError\n");
	/* куча -- bytearray; растёт ровно на запрошенное, extend(bytes(d)):
	 * bytes(d) берётся через calloc и не держит вторую обнулённую копию,
	 * как extend(bytearray(d)). mmap не используем: в песочницах он
	 * эмулируется и выделяет память сразу. */
	if (use_libpy) {
		printf("import libpy as _libpy\n");
		printf("_lrt = _libpy.get_runtime(line_buffered=True if _os.environ.get('PCC_LINE_BUFFERED') else None)\n");
		printf("HEAP = _lrt.mem.buf\n");
	} else {
		printf("HEAP = bytearray(1 << 20)     # общая куча: статика, кадры, malloc\n");
	}
	/* представления memoryview тип x сдвиг (подход cpyast): _VI = [_VI0.._VI3]
	 * и т.д.; пока они есть, bytearray не растёт -- при росте отпускаются и
	 * строятся заново, рост x1.5 (иначе пересборка на каждый malloc) */
	printf("_M32 = 0xffffffff\n_S32 = 0x80000000\n_M64 = 0xffffffffffffffff\n_S64 = 1 << 63\n");
	printf("_VSPEC = (('b', 1), ('H', 2), ('h', 2), ('I', 4), ('i', 4), ('f', 4),\n"
	       "          ('Q', 8), ('q', 8), ('d', 8))\n"
	       "_VHOLD = []\n"
	       "def _vbuild():\n"
	       "    base = memoryview(HEAP)\n"
	       "    n = len(HEAP)\n"
	       "    g = globals()\n"
	       "    _VHOLD.append(base)\n"
	       "    for f, sz in _VSPEC:\n"
	       "        if n %% sz:\n"
	       "            sl = base[:(n // sz) * sz]\n"
	       "            _VHOLD.append(sl)\n"
	       "            cv = sl.cast(f)\n"
	       "        else:\n"
	       "            cv = base.cast(f)\n"
	       "        _VHOLD.append(cv)\n"
	       "        g['_V%%s0' %% f] = cv\n"
	       "def _vrelease():\n"
	       "    g = globals()\n"
	       "    for f, _ in _VSPEC:\n"
	       "        g.pop('_V%%s0' %% f, None)\n"
	       "    for mv in reversed(_VHOLD):\n"
	       "        mv.release()\n"
	       "    _VHOLD.clear()\n"
	       "def _reserve(n):\n"
	       "    if n > len(HEAP):\n"
	       "        m = len(HEAP) * 3 // 2\n"
	       "        t = ((n if n > m else m) + 7) & ~7\n"
	       "        _vrelease()\n"
	       "        HEAP.extend(bytes(t - len(HEAP)))\n"
	       "        _vbuild()\n"
	       "_vbuild()\n");
	if (use_libpy) {
		printf("if hasattr(_lrt.mem, 'add_grow_hooks'):\n"
		       "    _lrt.mem.add_grow_hooks(_vrelease, _vbuild)\n"
		       "    def _reserve(n): _lrt.mem.reserve(n)\n"
		       "else:\n"
		       "    _orig_reserve = _lrt.mem.reserve\n"
		       "    def _reserve(n):\n"
		       "        if n <= len(HEAP): return True\n"
		       "        _vrelease()\n"
		       "        _ok = _orig_reserve(n)\n"
		       "        _vbuild()\n"
		       "        return _ok\n"
		       "    _lrt.heap._reserve = _reserve\n");
		printf("_heap = _lrt.heap\n");
		printf("_alloc = _malloc = _heap.malloc\n"
		       "_calloc, _realloc, _free = _heap.calloc, _heap.realloc, _heap.free\n");
	} else if (u_alloc) {
		printf("import types as _types\n");
		emit_libpy_alloc();
		printf("_lalloc = _types.ModuleType('libpy_alloc')\n"
		       "exec(compile(_LIBPY_ALLOC_SRC, 'libpy/alloc.py', 'exec'), _lalloc.__dict__)\n"
		       "del _LIBPY_ALLOC_SRC\n"
		       "def _reserve_ok(n): _reserve(n); return True\n"
		       "_heap = _lalloc.TLSFHeap(lambda: HEAP, _reserve_ok, 16, True)\n"
		       "_alloc = _malloc = _heap.malloc\n"
		       "_calloc, _realloc, _free = _heap.calloc, _heap.realloc, _heap.free\n");
	} else {
		printf("_heap = None\n"
		       "def _alloc(n):\n"
		       "    global HP\n"
		       "    sz = (n + 15) & ~15 or 16\n"
		       "    p = HP; HP += sz\n"
		       "    if HP > len(HEAP): _reserve(HP)\n"
		       "    return p\n");
	}
	printf("def W(x, b):                 # приведение к знаковому типу шириной b\n"
	       "    x &= (1 << b) - 1\n"
	       "    return x - (1 << b) if x & (1 << (b - 1)) else x\n");
	printf("def U(x, b): return x & ((1 << b) - 1)   # к беззнаковому шириной b\n");
	printf("def tdiv(a, b):              # деление и остаток как в C -- к нулю\n"
	       "    q = abs(a) // abs(b)\n"
	       "    return -q if (a < 0) != (b < 0) else q\n");
	printf("def tmod(a, b): return a - tdiv(a, b) * b\n");
	/* C float: округление до binary32 через struct (без numpy).
	 * Операнды уже binary32, а double вмещает их точный результат с
	 * запасом (53 >= 2*24+2), поэтому round32(a op b) -- верное
	 * округление IEEE для + - * /. */
	printf("_F32 = Struct('<f')\n"
	       "_f32p, _f32u = _F32.pack, _F32.unpack\n"
	       "def f32(x):                  # C float: 32 бита\n"
	       "    try:\n"
	       "        return _f32u(_f32p(x))[0]\n"
	       "    except (OverflowError, _StructError):   # int шире float -- struct.error\n"
	       "        return _inf if x > 0 else -_inf\n");
	printf("def fadd(a, b): return f32(a + b)\n");
	printf("def fsub(a, b): return f32(a - b)\n");
	printf("def fmul(a, b): return f32(a * b)\n");
	printf("def _div0(a, b):             # IEEE: x/0\n"
	       "    if a != a or a == 0:\n"
	       "        return _nan\n"
	       "    return _inf if (a > 0) == (_copysign(1.0, b) > 0) else -_inf\n");
	printf("def fdiv(a, b): return f32(a / b) if b else _div0(a, b)\n");
	printf("def ddiv(a, b): return a / b if b else _div0(a, b)\n");
	/* доступ к памяти по байтовому адресу: предкомпилированные Struct
	 * (бенч: pack_into/unpack_from ~= memoryview и быстрее int.to_bytes) */
	printf("_Sb, _SB = Struct('<b'), Struct('<B')\n");
	printf("_Sh, _SH = Struct('<h'), Struct('<H')\n");
	printf("_Si, _SI = Struct('<i'), Struct('<I')\n");
	printf("_Sq, _SQ = Struct('<q'), Struct('<Q')\n");
	printf("_Sf, _Sd = Struct('<f'), Struct('<d')\n");
	printf("_ld1, _ld2, _ld4, _ld8 = (_SB.unpack_from, _SH.unpack_from,\n"
	       "                         _SI.unpack_from, _SQ.unpack_from)\n");
	printf("_lds1, _lds2, _lds4, _lds8 = (_Sb.unpack_from, _Sh.unpack_from,\n"
	       "                            _Si.unpack_from, _Sq.unpack_from)\n");
	printf("_st1, _st2, _st4, _st8 = (_SB.pack_into, _SH.pack_into,\n"
	       "                         _SI.pack_into, _SQ.pack_into)\n");
	printf("_ldf, _ldd = _Sf.unpack_from, _Sd.unpack_from\n");
	printf("_stf, _std = _Sf.pack_into, _Sd.pack_into\n");
	printf("M64 = (1 << 64) - 1\n");
	printf("def _ld16(a):\n"
	       "    v = _ld8(HEAP, a)[0] | (_ld8(HEAP, a + 8)[0] << 64)\n"
	       "    return v - (1 << 128) if v & (1 << 127) else v\n");
	printf("def _st16(a, v):\n"
	       "    v &= (1 << 128) - 1\n"
	       "    _st8(HEAP, a, v & M64)\n"
	       "    _st8(HEAP, a + 8, v >> 64)\n");
	printf("def _ldu16(a):              # беззнаковое 128-битное: без знака\n"
	       "    return _ld8(HEAP, a)[0] | (_ld8(HEAP, a + 8)[0] << 64)\n");
	printf("def _num(s):                # C-литерал -> Python float\n"
	       "    s = s.rstrip('fFlL')\n"
	       "    return float.fromhex(s) if 'x' in s.lower() else float(s)\n");
	printf("def _dec(t, w0, w1):        # scon pcc: знак, exp(8, bias 128), мантисса\n"
	       "    if ((w0 >> 7) & 0xff) == 0:   # нулевая экспонента -- ноль (у pcc 0.0 = 0x8000)\n"
	       "        return 0.0\n"
	       "    e = ((w0 >> 7) & 0xff) - 128\n"
	       "    if t == 'f':            # float: 24 бита, одно слово\n"
	       "        m = (((w0 & 0x7f) | 0x80) << 16) | (w0 >> 16)\n"
	       "        n = 24\n"
	       "    else:                   # double: 56 бит, два слова (половинки в обратном порядке)\n"
	       "        m = (((w0 & 0x7f) | 0x80) << 48) | ((w0 >> 16) << 32) | \\\n"
	       "            ((w1 & 0xffff) << 16) | (w1 >> 16)\n"
	       "        n = 56\n"
	       "    if m == 0:\n"
	       "        return 0.0\n"
	       "    v = float(m) * 2.0 ** (e - n)\n"
	       "    return -v if w0 & 0x8000 else v\n");
	/* --- подмножество libc --- */
	printf("def _asg(a, v, sz, sgn):    # присваивание внутри выражения\n"
	       "    if sz == 16:\n"
	       "        _st16(a, v)\n"
	       "        return _ld16(a) if sgn else _ldu16(a)\n"
	       "    if sz == -4:\n"
	       "        _stf(HEAP, a, v)\n"
	       "        return _ldf(HEAP, a)[0]\n"
	       "    if sz == -8:\n"
	       "        _std(HEAP, a, v)\n"
	       "        return _ldd(HEAP, a)[0]\n"
	       "    if sz == 1:\n"
	       "        _st1(HEAP, a, v & 0xff)\n"
	       "        return (_lds1 if sgn else _ld1)(HEAP, a)[0]\n"
	       "    if sz == 2:\n"
	       "        _st2(HEAP, a, v & 0xffff)\n"
	       "        return (_lds2 if sgn else _ld2)(HEAP, a)[0]\n"
	       "    if sz == 4:\n"
	       "        _st4(HEAP, a, v & 0xffffffff)\n"
	       "        return (_lds4 if sgn else _ld4)(HEAP, a)[0]\n"
	       "    _st8(HEAP, a, v & 0xffffffffffffffff)\n"
	       "    return (_lds8 if sgn else _ld8)(HEAP, a)[0]\n");
	printf("def _cstr(p):               # C-строка в HEAP -> str\n"
	       "    e = HEAP.find(b'\\0', p)\n"
	       "    if e < 0:\n"
	       "        e = len(HEAP)\n"
	       "    return HEAP[p:e].decode('latin1')\n");
	/* LibPy: единое ядро (stdio, libc, libm, alloc) с отбором использованного */
	printf("def _rcs(p):\n"
	       "    if not p: return b''\n"
	       "    e = HEAP.find(0, p)\n"
	       "    return bytes(HEAP[p:e if e >= 0 else len(HEAP)])\n"
	       "def _rby(p, n): return bytes(HEAP[p:p+n])\n"
	       "def _wby(p, d): HEAP[p:p+len(d)] = d\n");
	if (use_libpy) {
		printf("_io, _lc, _lm = _lrt.stdio, _lrt.libc, _lrt.libm\n");
	} else {
		if (u_stdio || u_libc || u_libm)
			printf("import types as _types\n");
		if (u_stdio) {
			emit_libpy_stdio();
			printf("_lstdio = _types.ModuleType('libpy_stdio')\n"
			       "exec(compile(_LIBPY_STDIO_SRC, 'libpy/stdio.py', 'exec'), _lstdio.__dict__)\n"
			       "del _LIBPY_STDIO_SRC\n"
			       "_io = _lstdio.Stdio(_rcs, _rby, _wby, mlong=64, stdin_stream=_sys.stdin.buffer,\n"
			       "                    line_buffered=True if _os.environ.get('PCC_LINE_BUFFERED') else None)\n");
		} else {
			printf("_io = None\n");
		}
		if (u_libc) {
			emit_libpy_libc();
			printf("_llibc = _types.ModuleType('libpy_libc')\n"
			       "exec(compile(_LIBPY_LIBC_SRC, 'libpy/libc.py', 'exec'), _llibc.__dict__)\n"
			       "del _LIBPY_LIBC_SRC\n"
			       "_lc = _llibc.Libc(_io, _rcs, _rby, _wby, _alloc, _alloc, _os._exit, mlong=64)\n");
		}
		if (u_libm) {
			emit_libpy_libm();
			printf("_llibm = _types.ModuleType('libpy_libm')\n"
			       "exec(compile(_LIBPY_LIBM_SRC, 'libpy/libm.py', 'exec'), _llibm.__dict__)\n"
			       "del _LIBPY_LIBM_SRC\n"
			       "_lm = _llibm.Libm(lambda p, v: _std(HEAP, p, v), lambda p, v: _st4(HEAP, p, v & 0xffffffff))\n");
		}
	}
	if (use_libpy || u_stdio) {
		printf("_putchar, _getchar = _io.putchar, _io.getchar\n"
		       "_putc = _fputc = _io.fputc\n"
		       "_getc = _fgetc = _io.fgetc\n"
		       "_ungetc, _puts, _fputs, _fgets = _io.ungetc, _io.puts, _io.fputs, _io.fgets\n"
		       "_fread, _fwrite, _fopen, _fclose = _io.fread, _io.fwrite, _io.fopen, _io.fclose\n"
		       "_fflush, _feof, _ferror, _clearerr = _io.fflush, _io.feof, _io.ferror, _io.clearerr\n"
		       "_fseek, _ftell, _rewind = _io.fseek, _io.ftell, _io.rewind\n"
		       "_setvbuf, _setbuf, _setlinebuf = _io.setvbuf, _io.setbuf, _io.setlinebuf\n"
		       "_printf, _fprintf = _io.printf, _io.fprintf\n"
		       "_sprintf, _snprintf = _io.sprintf, _io.snprintf\n"
		       "def _exit(n):\n"
		       "    _io.close_files()\n"
		       "    _sys.exit(n)\n");
	}
	if (use_libpy || u_libc) {
		printf("_sscanf, _scanf, _fscanf, _gets = _lc.sscanf, _lc.scanf, _lc.fscanf, _lc.gets\n"
		       "_time, _clock, _difftime = _lc.time, _lc.clock, _lc.difftime\n"
		       "_localtime, _gmtime, _localtime_r, _gmtime_r = _lc.localtime, _lc.gmtime, _lc.localtime_r, _lc.gmtime_r\n"
		       "_mktime, _strftime, _asctime, _ctime = _lc.mktime, _lc.strftime, _lc.asctime, _lc.ctime\n"
		       "_gettimeofday, _clock_gettime, _nanosleep = _lc.gettimeofday, _lc.clock_gettime, _lc.nanosleep\n"
		       "_write, _read, _usleep, _sleep = _lc.write, _lc.read, _lc.usleep, _lc.sleep\n"
		       "_getpid, _getppid, _getuid, _geteuid, _getgid = _lc.getpid, _lc.getppid, _lc.getuid, _lc.geteuid, _lc.getgid\n"
		       "_isatty, _open, _creat, _close, _lseek = _lc.isatty, _lc.open, _lc.creat, _lc.close, _lc.lseek\n"
		       "_unlink, _access, __exit, _system = _lc.unlink, _lc.access, _lc._exit, _lc.system\n"
		       "_strtok, _strtok_r, _strcasecmp, _strncasecmp, _strndup = _lc.strtok, _lc.strtok_r, _lc.strcasecmp, _lc.strncasecmp, _lc.strndup\n");
	}
	if (use_libpy || u_libm) {
		printf("_sin, _cos, _tan, _asin, _acos, _atan, _atan2 = _lm.sin, _lm.cos, _lm.tan, _lm.asin, _lm.acos, _lm.atan, _lm.atan2\n"
		       "_sinh, _cosh, _tanh, _exp, _exp2, _expm1 = _lm.sinh, _lm.cosh, _lm.tanh, _lm.exp, _lm.exp2, _lm.expm1\n"
		       "_log, _log10, _log2, _log1p, _pow, _sqrt, _cbrt = _lm.log, _lm.log10, _lm.log2, _lm.log1p, _lm.pow, _lm.sqrt, _lm.cbrt\n"
		       "_hypot, _fabs, _copysign, _floor, _ceil, _trunc, _round = _lm.hypot, _lm.fabs, _lm.copysign, _lm.floor, _lm.ceil, _lm.trunc, _lm.round\n"
		       "_fmod, _remainder, _ldexp, _frexp, _modf = _lm.fmod, _lm.remainder, _lm.ldexp, _lm.frexp, _lm.modf\n"
		       "_fmin, _fmax, _isnan, _isinf, _isfinite, _signbit = _lm.fmin, _lm.fmax, _lm.isnan, _lm.isinf, _lm.isfinite, _lm.signbit\n");
	}
	printf("def _memcpy(d, s, k):\n    HEAP[d:d+k] = HEAP[s:s+k]\n    return d\n"
	       "def _stasg(d, s, k):\n    HEAP[d:d+k] = HEAP[s:s+k]\n    return d\n"
	       "def _stv(a, k): return HEAP[a:a+k]\n"
	       "def _memset(d, c, k):\n    HEAP[d:d+k] = bytes([c & 0xff]) * k\n    return d\n"
	       "def _atoi(p):\n"
	       "    s = _cstr(p).strip()\n"
	       "    n = 0\n"
	       "    i = 1 if s[:1] == '-' else 0\n"
	       "    while i < len(s) and s[i].isdigit():\n"
	       "        n = n * 10 + int(s[i])\n"
	       "        i += 1\n"
	       "    return -n if s[:1] == '-' else n\n"
	       "def _strlen(p):\n"
	       "    e = HEAP.find(b'\\0', p)\n"
	       "    return (e if e >= 0 else len(HEAP)) - p\n"
	       "def _strcmp(a, b):\n"
	       "    i = 0\n"
	       "    while HEAP[a+i] == HEAP[b+i] and HEAP[a+i]:\n"
	       "        i += 1\n"
	       "    return HEAP[a+i] - HEAP[b+i]\n"
	       "def _strncmp(a, b, n):\n"
	       "    i = 0\n"
	       "    while i < n:\n"
	       "        x, y = HEAP[a+i], HEAP[b+i]\n"
	       "        if x != y or x == 0:\n"
	       "            return x - y\n"
	       "        i += 1\n"
	       "    return 0\n"
	       "def _strchr(p, c):\n"
	       "    c &= 0xff\n"
	       "    while HEAP[p]:\n"
	       "        if HEAP[p] == c:\n"
	       "            return p\n"
	       "        p += 1\n"
	       "    return 0 if c else p\n"
	       "def _strstr(h, n):\n"
	       "    e = HEAP.find(0, n)\n"
	       "    nd = bytes(HEAP[n:e])\n"
	       "    z = HEAP.find(0, h)\n"
	       "    i = HEAP.find(nd, h, z if z >= 0 else len(HEAP))\n"
	       "    return 0 if i < 0 else i\n"
	       "def _strcspn(p, setp):\n"
	       "    i = 0\n"
	       "    while HEAP[p+i]:\n"
	       "        j = 0\n"
	       "        while HEAP[setp+j]:\n"
	       "            if HEAP[p+i] == HEAP[setp+j]:\n"
	       "                return i\n"
	       "            j += 1\n"
	       "        i += 1\n"
	       "    return i\n"
	       "def _strdup(s):\n"
	       "    n = _strlen(s) + 1\n"
	       "    p = _alloc(n)\n"
	       "    HEAP[p:p+n] = HEAP[s:s+n]\n"
	       "    return p\n"
	       "def _strtol(p, endp, base):\n"
	       "    q = p\n"
	       "    while HEAP[q] in (32, 9, 10, 13):\n"
	       "        q += 1\n"
	       "    neg = 0\n"
	       "    if HEAP[q] == 45:\n"
	       "        neg = 1\n"
	       "        q += 1\n"
	       "    elif HEAP[q] == 43:\n"
	       "        q += 1\n"
	       "    if HEAP[q] == 48 and HEAP[q+1] in (120, 88) and (base == 0 or base == 16):\n"
	       "        base = 16\n"
	       "        q += 2\n"
	       "    if base == 0:\n"
	       "        if HEAP[q] == 48:\n"
	       "            base = 8\n"
	       "            q += 1\n"
	       "        else:\n"
	       "            base = 10\n"
	       "    v = 0\n"
	       "    while True:\n"
	       "        c = HEAP[q]\n"
	       "        d = c - 48 if 48 <= c <= 57 else (c | 32) - 87 if 97 <= (c | 32) <= 122 else 99\n"
	       "        if d >= base:\n"
	       "            break\n"
	       "        v = v * base + d\n"
	       "        q += 1\n"
	       "    if endp:\n"
	       "        _st8(HEAP, endp, q)\n"
	       "    return -v if neg else v\n"
	       "_strtoll = _strtol\n"
	       "def _isalpha(c): return 97 <= (c | 32) <= 122\n"
	       "def _isdigit(c): return 48 <= c <= 57\n");
	printf("def _mkargv(lst):           # argv в HEAP: массив char*, NULL в конце\n"
	       "    ptrs = []\n"
	       "    for s in reversed(lst):\n"
	       "        b = s.encode('utf-8') + b'\\0'\n"
	       "        a = _alloc(len(b))\n"
	       "        HEAP[a:a+len(b)] = b\n"
	       "        ptrs.append(a)\n"
	       "    ptrs.reverse()\n"
	       "    a = _alloc((len(ptrs) + 1) * 8)\n"
	       "    for i in range(len(ptrs)):\n"
	       "        _st8(HEAP, a + i * 8, ptrs[i])\n"
	       "    _st8(HEAP, a + len(ptrs) * 8, 0)\n"
	       "    return len(ptrs), a\n");
	if (use_libpy) {
		printf("_LongJmp = _libpy.LongJmp\n"
		       "_longjmp = __longjmp = _siglongjmp = _lc.longjmp\n"
		       "_vprintf, _vfprintf, _vsprintf, _vsnprintf = _io.vprintf, _io.vfprintf, _io.vsprintf, _io.vsnprintf\n"
		       "___errno_location = _lc.errno_location\n"
		       "_strtod, _strtof, _strtold = _lc.strtod, _lc.strtof, _lc.strtold\n"
		       "_strtol, _strtoll, _strtoul, _strtoull = _lc.strtol, _lc.strtoll, _lc.strtoul, _lc.strtoull\n"
		       "_getenv = _lc.getenv\n"
		       "def _qsort(base, nmemb, size, cmp_id): _lc.qsort(base, nmemb, size, _FTAB[cmp_id])\n"
		       "_getcwd, _realpath, _remove, _fdopen = _lc.getcwd, _lc.realpath, _lc.remove, _lc.fdopen\n"
		       "_strcpy, _strncpy, _strcat, _strrchr, _strdup = _lc.strcpy, _lc.strncpy, _lc.strcat, _lc.strrchr, _lc.strdup\n"
		       "_memcmp, _memchr, _memmove = _lc.memcmp, _lc.memchr, _lc.memmove\n"
		       "_strpbrk, _strerror, _isalnum, _ldexpl = _lc.strpbrk, _lc.strerror, _lc.isalnum, _lm.ldexp\n"
		       "_signal, _sigemptyset, _sigaction = _lc.signal, _lc.sigemptyset, _lc.sigaction\n"
		       "_sem_init, _sem_wait, _sem_post, _sem_destroy = _lc.sem_init, _lc.sem_wait, _lc.sem_post, _lc.sem_destroy\n");
	} else {
		printf("class _LongJmp(Exception):\n"
		       "    __slots__ = ('buf', 'val')\n"
		       "    def __init__(self, buf, val=1):\n"
		       "        self.buf = int(buf); self.val = int(val) or 1\n"
		       "def _longjmp(buf, val=1): raise _LongJmp(buf, val)\n"
		       "__longjmp = _siglongjmp = _longjmp\n");
	}
}


/* setjmp/longjmp: функции с setjmp переводятся на диспетчер pc с try/except _LongJmp */
#define MAXSJ 32
static int is_setjmp_name(const char *s)
{
	return strcmp(s, "_setjmp") == 0 || strcmp(s, "__setjmp") == 0 ||
	       strcmp(s, "___setjmp") == 0 || strcmp(s, "_sigsetjmp") == 0 ||
	       strcmp(s, "__sigsetjmp") == 0 || strcmp(s, "___sigsetjmp") == 0;
}

static int match_setjmp_stmt(Node *n, Node **out_lhs, Node **out_buf)
{
	Node *call = NULL;
	Node *lhs = NULL;
	Node *args[16];
	int nargs = 0;
	if (!n)
		return 0;
	if (n->op == 49 && n->r) {
		Node *r = n->r;
		if (r->op == 50 && r->l)
			r = r->l;
		if (r->op == 41 && r->l && r->l->op == 4 && is_setjmp_name(r->l->name)) {
			lhs = n->l;
			call = r;
		}
	} else if (n->op == 41 && n->l && n->l->op == 4 && is_setjmp_name(n->l->name)) {
		call = n;
	}
	if (!call)
		return 0;
	if (call->r)
		flatten_args(call->r, args, &nargs);
	if (nargs < 1)
		return 0;
	*out_lhs = lhs;
	*out_buf = args[0];
	return 1;
}

static void scan_maxtemp(Node *n, long long *mx)
{
	if (!n)
		return;
	if (n->op == 8 && n->rval > *mx)
		*mx = n->rval;
	scan_maxtemp(n->l, mx);
	scan_maxtemp(n->r, mx);
}

static Node **find_nested_setjmp(Node **np)
{
	Node *n = *np;
	Node **hit;
	if (!n)
		return NULL;
	if (n->op == 41 && n->l && n->l->op == 4 && is_setjmp_name(n->l->name))
		return np;
	if ((hit = find_nested_setjmp(&n->l)) != NULL)
		return hit;
	if ((hit = find_nested_setjmp(&n->r)) != NULL)
		return hit;
	return NULL;
}

static void emit_sj_assign(Node *lhs, const char *val_expr, int pad_n)
{
	int k;
	if (!lhs)
		return;
	for (k = 0; k < pad_n; k++)
		putchar(' ');
	if (lhs->op == 8 && memtemp(lhs) < 0) {
		printf("t%lld = %s\n", lhs->rval, val_expr);
		return;
	}
	if (lhs->op == 2 && gpromoted(lhs->name)) {
		printf("G%s = %s\n", lhs->name, val_expr);
		return;
	}
	if (lhs->op == 23) {
		long long lo;
		int po;
		if (is_slotplus(lhs->l, &po) && ppromoted(po)) {
			printf("p%d = %s\n", po, val_expr);
			return;
		}
		if (slotoff(lhs, &lo) && lpromoted(lo)) {
			printf("l%lld = %s\n", lo, val_expr);
			return;
		}
	}
	/* Fallback: memory store */
	printf("_st4(HEAP, ");
	emit_expr(lhs->op == 23 ? lhs->l : lhs, (lhs->op == 23 ? lhs->l : lhs)->ty);
	printf(", (%s) & 0xffffffff)\n", val_expr);
}

static int nostruct, sstats;

int main(int argc, char **argv)
{
	FILE *f;
	static char buf[MAXLINE];
	char fname[256] = "";
	int retlbl = -1;
	int have_main = 0;
	int i, start;
	while (argc > 2 && argv[1][0] == '-') {
		if (strcmp(argv[1], "-nostruct") == 0)
			nostruct = 1;           /* прежний диспетчер pc везде */
		else if (strcmp(argv[1], "-stats") == 0)
			sstats = 1;
		else if (strcmp(argv[1], "-noviews") == 0)
			noviews = 1;
		else if (strcmp(argv[1], "-nofuse") == 0)
			nofuse = 1;
		else if (strcmp(argv[1], "-nosharedtail") == 0)
			nosharedtail = 1;
		else if (strcmp(argv[1], "-noglobals") == 0)
			noglobals = 1;          /* вся статика в HEAP */
		else if (strcmp(argv[1], "-use-libpy") == 0)
			use_libpy = 1;          /* динамический импорт LibPy */
		else if (strcmp(argv[1], "-fno-wrapv") == 0)
			nowrapv = 1;            /* без заворота signed overflow */
		else if (strcmp(argv[1], "-faligned") == 0)
			faligned = 1;           /* естественное выравнивание (по умолчанию) */
		else if (strcmp(argv[1], "-funaligned") == 0)
			faligned = 0;           /* разрешить невыровненные обращения (pack(1), касты) */
		else
			break;
		argv++;
		argc--;
	}
	if (argc < 2) {
		fprintf(stderr, "usage: cc2.python [-nostruct] [-stats] <ir-file>\n");
		return 1;
	}
	f = fopen(argv[1], "r");
	if (!f) { perror(argv[1]); return 1; }
	while (fgets(buf, sizeof(buf), f)) {
		if (nlines >= caplines) {
			caplines = caplines ? caplines * 2 : 65536;
			lines = realloc(lines, (size_t)caplines * sizeof(char *));
			if (!lines) { fprintf(stderr, "cc2.python: out of memory\n"); return 1; }
		}
		lines[nlines++] = strdup(buf);
	}
	fclose(f);

	/* статика: ширины доступа из кода, затем адреса */
	for (i = 0; i < nlines; i++) {
		char nm[256];
		if (lines[i][0] == '"')
			note_access(lines[i]);
		else if (lines[i][0] == '!' &&
		    sscanf(lines[i] + 2, "%*d %*d %*d %*d %*d %255s", nm) == 1) {
			if (ndeffn >= MAXFN) {
				fprintf(stderr, "cc2.python: too many functions\n");
				return 1;
			}
			snprintf(deffn[ndeffn++], sizeof deffn[0], "%s", nm);
		}
	}
	measure_statics();
	gp_analyze();

	scan_ir_usage();
	emit_runtime();

	/* собрать элементы: метки и деревья-операторы */
	for (i = 0; i < nlines; i++) {
		char *ln = lines[i];
		if (ln[0] == '!') {
			if (sscanf(ln + 2, "%*d %*d %*d %*d %*d %255s", fname) != 1)
				fname[0] = 0;
			nitems = 0;
			np = 0;
			nsa = 0;
			npa = 0;
			nla = 0;
			has_vararg = 0;
			va_off = 0;
			npool = 0;      /* узлы живут только внутри функции */
			retlbl = -1;
			continue;
		}
		if (ln[0] == '$') {
			char sfn[256];
			int so, ss;
			long long lo;
			/* только своя функция: при инлайне строка едет в чужое тело */
			if (sscanf(ln + 1, " @starg %255s %d %d", sfn, &so, &ss) == 3 &&
			    strcmp(sfn, fname) == 0 && nsa < 64) {
				saoff[nsa] = so;
				sasz[nsa] = ss;
				nsa++;
			}
			else if (sscanf(ln + 1, " @vararg %255s %d", sfn, &so) == 2 &&
			    strcmp(sfn, fname) == 0) {
				has_vararg = 1;
				va_off = so;
			}
			else if (sscanf(ln + 1, " @param %255s %d %d", sfn, &so, &ss) == 3 &&
			    strcmp(sfn, fname) == 0 && npa < 64) {
				paoff[npa] = so;
				paty[npa] = ss;
				npa++;
			}
			else if (sscanf(ln + 1, " @laddr %255s %lld %d", sfn, &lo, &ss) == 3 &&
			    strcmp(sfn, fname) == 0) {
				/* раньше sscanf писал прямо в laoff[nla] до проверки
				 * границы: 257-я запись -- запись за массив (UB) */
				if (nla >= MAXLADDR) {
					fprintf(stderr, "cc2.python: %s: too many @laddr "
					    "(> %d)\n", fname, MAXLADDR);
					return 1;
				}
				laoff[nla] = lo;
				lasz[nla] = ss;
				nla++;
			}
			continue;
		}
		if (ln[0] == '^') {
			items[nitems].kind = 1;
			items[nitems].label = atoi(ln + 1);
			items[nitems].n = NULL;
			nitems++;
			continue;
		}
		if (ln[0] == '"') {
			curline2 = i;
			items[nitems].kind = 0;
			items[nitems].label = 0;
			items[nitems].n = parse_node();
			nitems++;
			i = curline2 - 1;
			continue;
		}
		if (ln[0] == '%') {
			int autos, lbl, tmpnum, lblnum, psize = 0, k, frame, hasframe;
			char nm[256] = "";
			if (sscanf(ln + 1, "%d %d %d %d %255s",
			           &autos, &lbl, &tmpnum, &lblnum, nm) >= 2)
				retlbl = lbl;
			/* параметры: смещения и ширины -- из обращений в теле.
			 * cc0 для этой цели работает с -xtemps (см. arch/python/code.c):
			 * каждый параметр копируется во временную на входе, поэтому
			 * в теле видны все параметры и их раскладка восстанавливается
			 * точно -- как у вызывающего. */
			if (!nofuse)
				fuse_pk();
			np = 0;
			for (k = 0; k < nsa; k++)
				addparam(saoff[k], sasz[k], PTY_STRUCT);
			for (k = 0; k < npa; k++)
				addparam(paoff[k], objbytes(paty[k]), paty[k]);
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0)
					scanparams(items[k].n);
			{
				int off = ARGINIT / SZCHAR;
				for (k = 0; k < np; k++) {
					int al;
					if (pty[k] == PTY_STRUCT) {
						/* смещение -- от фронтенда (выравнивание полей) */
						if (poff[k] < off)
							goto badmap;
						off = poff[k] + ((pw[k] + 3) & ~3);
						continue;
					}
					al = talign_b(pty[k]);
					off = (off + al - 1) & ~(al - 1);
					if (poff[k] != off) {
					badmap:
						fprintf(stderr, "cc2.python: %s: cannot map "
						    "parameters (offset %d, expected %d; "
						    "is cc0 run without -xtemps?)\n",
						    fname[0] ? fname : nm, poff[k], off);
						return 1;
					}
					off += argadvance(pty[k]);
				}
			}
			for (k = 0; k < np; k++)
				pbad[k] = pty[k] == PTY_STRUCT;     /* всегда в кадре */
			nloc = 0;
			nlbad_addr = 0;
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0) {
					pscan(items[k].n);
					lscan(items[k].n);
				}
			lfinalize();
			/* в HEAP -- только параметры, к которым обращаются не чтением */
			for (k = 0; k < np; k++)
				if (pbad[k]) {
					int e = poff[k] + ((pw[k] + 3) & ~3);
					if (e > psize)
						psize = e;
				}
			if (has_vararg && va_off > psize)
				psize = va_off;
			psize = (psize + 15) & ~15;     /* fb выровнен по 16 */
			/* временные со взятым адресом -- слоты ниже локалов */
			nmt = 0;
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0)
					scanmemtemps(items[k].n, (autos + 15) & ~15);
			frame = nmt ? ((autos + 15) & ~15) + 16 * nmt : autos;
			frame = (frame + 15) & ~15;
			/* результат STCALL -- в статическом буфере вызываемой функции;
			 * у каждого места вызова свой слот в кадре, куда результат
			 * копируется сразу (f(mk(1), mk(2)) иначе видит один буфер) */
			nstslot = 0;
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0)
					scanstcalls(items[k].n, &frame);
			/* кадр нужен, только если к нему обращаются: под -xtemps
			 * у функции без массивов и взятых адресов его нет */
			hasframe = psize > 0 || nmt > 0 || nstslot > 0 || has_vararg;
			if (!hasframe)
				for (k = 0; k < nitems && !hasframe; k++)
					if (items[k].kind == 0 && uses_fb(items[k].n))
						hasframe = 1;
			/* выдать функцию */
			printf("\ndef %s(", fname[0] ? fname : nm);
			for (k = 0; k < np; k++)
				printf("%sp%d", k ? ", " : "", poff[k]);
			if (has_vararg)
				printf("%s*_va", np ? ", " : "");
			else
				printf("%s*_extra", np ? ", " : "");
			printf("):\n");
			{
				int first = 1;
				memset(gp_wr, 0, nacc);
				for (k = 0; k < nitems; k++)
					if (items[k].kind == 0)
						gp_scanwr(items[k].n);
				for (k = 0; k < nacc; k++)
					if (gp_wr[k]) {
						printf(first ? "    global G%s" : ", G%s",
						    acc[k].name);
						first = 0;
					}
				if (!first)
					putchar('\n');
			}
			/* проверка и вынос вложенных вызовов setjmp (if (setjmp(env) == 0), switch и т.д.) */
			int nsj = 0, sj_lab[MAXSJ];
			Node *sj_lhs[MAXSJ], *sj_buf[MAXSJ], *sj_node[MAXSJ];
			{
				int maxlab = retlbl > 0 ? retlbl : 1000;
				long long maxtemp = 0;
				for (k = 0; k < nitems; k++) {
					if (items[k].kind == 1 && items[k].label > maxlab)
						maxlab = items[k].label;
					else if (items[k].kind == 0)
						scan_maxtemp(items[k].n, &maxtemp);
				}
				for (k = 0; k < nitems; k++) {
					Node *lhs = NULL, *sbuf = NULL;
					if (items[k].kind != 0)
						continue;
					if (!match_setjmp_stmt(items[k].n, &lhs, &sbuf)) {
						Node **slot;
						while ((slot = find_nested_setjmp(&items[k].n)) != NULL &&
						    npool + 2 <= MAXNODE && nitems + 2 < MAXNODE) {
							Node *call = *slot;
							Node *tmp = &pool[npool++];
							Node *asg = &pool[npool++];
							memset(tmp, 0, sizeof *tmp);
							tmp->op = 8;
							tmp->ty = call->ty ? call->ty : T_INT;
							tmp->rval = ++maxtemp;
							memset(asg, 0, sizeof *asg);
							asg->op = 49;
							asg->ty = tmp->ty;
							asg->l = tmp;
							asg->r = call;
							*slot = tmp;
							memmove(&items[k + 1], &items[k],
							    (nitems - k) * sizeof items[0]);
							items[k].kind = 0;
							items[k].label = 0;
							items[k].n = asg;
							nitems++;
							k++;
						}
					}
				}
				for (k = 0; k < nitems; k++) {
					Node *lhs = NULL, *sbuf = NULL;
					if (items[k].kind == 0 &&
					    match_setjmp_stmt(items[k].n, &lhs, &sbuf) &&
					    nsj < MAXSJ && nitems + 1 < MAXNODE) {
						int slab = ++maxlab;
						sj_lab[nsj] = slab;
						sj_lhs[nsj] = lhs;
						sj_buf[nsj] = sbuf;
						sj_node[nsj] = items[k].n;
						nsj++;
						memmove(&items[k + 2], &items[k + 1],
						    (nitems - k - 1) * sizeof items[0]);
						items[k + 1].kind = 1;
						items[k + 1].label = slab;
						items[k + 1].n = NULL;
						nitems++;
						k++; /* пропустить вставленную метку */
					}
				}
			}
			int heapframe = hasframe && (frame + psize > 256);
			const char *fp = hasframe ? "    " : "";
			if ((hasframe && !heapframe) || nsj)
				printf("    global SP\n");
			if (hasframe) {
				/* стек 256*64 (16 KiB): кадры > 256 Б сразу в кучу,
				 * <= 256 Б на стек с fallback в кучу при _spn > HP;
				 * освобождение и откат SP гарантированы в finally */
				if (heapframe) {
					if (has_vararg)
						printf("    _hf = _malloc(%d + ((len(_va) * 8 + 15) & ~15))\n", frame + psize);
					else
						printf("    _hf = _malloc(%d)\n", frame + psize);
					printf("    if not _hf: raise MemoryError(\"out of memory\")\n");
					printf("    fb = _hf + %d\n", frame);
				} else {
					printf("    _sp0 = SP\n");
					if (has_vararg) {
						printf("    _fsz = %d + ((len(_va) * 8 + 15) & ~15)\n", frame + psize);
						printf("    _spn = _sp0 + _fsz\n");
					} else {
						printf("    _spn = _sp0 + %d\n", frame + psize);
					}
					printf("    if _spn <= HP:\n");
					printf("        fb = _sp0 + %d\n", frame);
					printf("        SP = _spn\n");
					printf("        _hf = 0\n");
					printf("    else:\n");
					if (has_vararg)
						printf("        _hf = _malloc(_fsz)\n");
					else
						printf("        _hf = _malloc(%d)\n", frame + psize);
					printf("        if not _hf: raise MemoryError(\"out of memory\")\n");
					printf("        fb = _hf + %d\n", frame);
				}
				printf("    try:\n");
			}
			printf("%s    t0 = 0\n%s    a0 = 0\n", fp, fp);
			for (k = 0; k < nloc; k++)
				if (!lbad[k])
					printf("%s    l%lld = 0\n", fp, loff[k]);
			for (k = 0; k < np; k++) {
				if (!pbad[k]) {
					int b;
					if (is_pointer(pty[k]) || is_float(pty[k]))
						continue;
					b = tybits(pty[k]);
					if (b == 32) {
						if (is_unsigned(pty[k]))
							printf("%s    p%d &= _M32\n", fp, poff[k]);
						else
							printf("%s    p%d = ((p%d + _S32) & _M32) - _S32\n",
							    fp, poff[k], poff[k]);
					} else if (b > 0 && b < 64) {
						if (is_unsigned(pty[k]))
							printf("%s    p%d &= 0x%llx\n", fp, poff[k], (1ULL << b) - 1);
						else
							printf("%s    p%d = ((p%d + 0x%llx) & 0x%llx) - 0x%llx\n",
							    fp, poff[k], poff[k], 1ULL << (b - 1), (1ULL << b) - 1, 1ULL << (b - 1));
					} else if (b == 64) {
						if (is_unsigned(pty[k]))
							printf("%s    p%d &= _M64\n", fp, poff[k]);
						else
							printf("%s    p%d = ((p%d + _S64) & _M64) - _S64\n",
							    fp, poff[k], poff[k]);
					}
					continue;
				}
				printf("%s    ", fp);
				emit_param_store(poff[k], pty[k]);
				printf("\n");
			}
			if (has_vararg) {
				printf("%s    for _vi, _vv in enumerate(_va):\n", fp);
				printf("%s        if isinstance(_vv, float):\n", fp);
				printf("%s            _std(HEAP, fb + %d + _vi * 8, _vv)\n", fp, va_off);
				printf("%s        elif isinstance(_vv, (bytes, bytearray)):\n", fp);
				printf("%s            HEAP[fb + %d + _vi * 8 : fb + %d + _vi * 8 + len(_vv)] = _vv\n", fp, va_off, va_off);
				printf("%s        else:\n", fp);
				printf("%s            _st8(HEAP, fb + %d + _vi * 8, _vv & _M64)\n", fp, va_off);
			}
			/* структурный вывод; отказ или setjmp -- диспетчер pc */
			if (!nostruct && nsj == 0 && emit_structured(retlbl, hasframe, frame))
				start = nitems + 1;
			else {
				ind = (hasframe ? 4 : 0) + (nsj ? 16 : 12);
				if (nsj)
					printf("%s    _sj = {}\n", fp);
				printf("%s    pc = %d\n", fp, nitems > 0 && items[0].kind == 1 ?
				       items[0].label : 0);
				printf("%s    while True:\n", fp);
				if (nsj)
					printf("%s        try:\n", fp);
				start = 0;
			}
			{
				const char *p4 = nsj ? "    " : "";
				for (; start < nitems; ) {
					int lab, j, next;
					Node *lastgoto = NULL;
					if (items[start].kind != 1) { start++; continue; }
					lab = items[start].label;
					next = -1;
					for (j = start + 1; j < nitems; j++)
						if (items[j].kind == 1) { next = items[j].label; break; }
					tbw_reset();
					printf("%s%s        if pc == %d:\n", fp, p4, lab);
					if (lab == retlbl) {
						/* хвост возврата: r0 = <значение>, затем выход */
						for (j = start + 1;
						     j < nitems && items[j].kind == 0; j++)
							emit_stmt(items[j].n);
						printf("%s%s            return a0\n", fp, p4);
					} else {
						int hit_sj = -1;
						for (j = start + 1;
						     j < nitems && items[j].kind == 0; j++) {
							Node *n = items[j].n;
							if (n && n->op == 54) {
								lastgoto = n;
								break;
							}
							if (nsj) {
								int si;
								for (si = 0; si < nsj; si++)
									if (sj_node[si] == n) { hit_sj = si; break; }
								if (hit_sj >= 0) {
									printf("%s%s            _sjb = ", fp, p4);
									emit_expr(sj_buf[hit_sj], sj_buf[hit_sj]->ty);
									printf("\n%s%s            _sj[_sjb] = (%d, SP, %d)\n",
									    fp, p4, sj_lab[hit_sj], hit_sj);
									emit_sj_assign(sj_lhs[hit_sj], "0", ind);
									printf("%s%s            pc = %d\n%s%s            continue\n",
									    fp, p4, sj_lab[hit_sj], fp, p4);
									j++;
									break;
								}
							}
							emit_stmt(n);
						}
						if (hit_sj >= 0) {
							/* уже выдали pc = sj_lab; continue */
						} else if (lastgoto)
							emit_stmt(lastgoto);   /* pc = ..; continue */
						else if (j < nitems && items[j].kind == 1) {
							printf("%s%s            pc = %d\n", fp, p4, items[j].label);
						} else {
							if (next < 0)
								next = retlbl;
							printf("%s%s            pc = %d\n", fp, p4, next);
							printf("%s%s            continue\n", fp, p4);
						}
					}
					{
						int oldstart = start;
						start = j;
						if (j == oldstart) break; /* нет прогресса */
					}
				}
				if (nsj) {
					int si;
					printf("%s        except _LongJmp as _lj:\n", fp);
					printf("%s            _sje = _sj.get(_lj.buf)\n", fp);
					printf("%s            if _sje is None: raise\n", fp);
					printf("%s            pc = _sje[0]\n", fp);
					printf("%s            SP = _sje[1]\n", fp);
					{
						int first_sj = 1;
						for (si = 0; si < nsj; si++) {
							if (!sj_lhs[si])
								continue;
							printf("%s            %sif _sje[2] == %d:\n", fp, first_sj ? "" : "el", si);
							first_sj = 0;
							emit_sj_assign(sj_lhs[si], "_lj.val", hasframe ? 20 : 16);
						}
					}
					printf("%s            continue\n", fp);
				}
			}
			if (hasframe) {
				printf("    finally:\n");
				if (heapframe) {
					printf("        _free(_hf)\n");
				} else {
					printf("        if _hf:\n");
					printf("            _free(_hf)\n");
					printf("        else:\n");
					printf("            SP = _sp0\n");
				}
			}
			if (fname[0] && strcmp(fname, "_main") == 0) {
				int k;
				have_main = 1;
				main_pn = np < 8 ? np : 8;
				for (k = 0; k < main_pn; k++)
					main_poff[k] = poff[k];
			}
			fname[0] = 0;
			continue;
		}
	}
	printf("\n# --- статика ---\n");
	printf("SP = %lld\n", (static_end + 63) & ~63LL);
	printf("HP = SP + (256 * 64)\n");
	printf("_reserve(HP)                  # статика + стек\n");
	printf("if _heap is not None: _heap.set_brk(HP)\n");
	emit_statics();
	gp_init();
	/* таблица указателей на функции -- после статики: её данные тоже
	 * могут добавить внешние функции */
	{
		int k;
		printf("_FTAB = [None");
		for (k = 0; k < ndeffn; k++)
			printf(", %s", deffn[k]);
		for (k = 0; k < nextfn; k++)
			printf(", %s", extfn[k]);
		printf("]\n");
	}
	if (have_main) {
		/* как у C: код возврата main, без лишнего вывода в stdout;
		 * буфер stdout сбрасывается и при исключении */
		printf("\nif __name__ == \"__main__\":\n");
		printf("    try:\n");
		if (main_pn) {
			int k;
			printf("        _argc, _argvp = _mkargv(_sys.argv)\n");
			printf("        _r = _main(");
			for (k = 0; k < main_pn; k++)
				printf("%s%s", k ? ", " : "",
				    k == 0 ? "_argc" : k == 1 ? "_argvp" : "0");
			printf(")\n");
		} else {
			printf("        _r = _main()\n");
		}
		printf("    finally:\n");
		printf("        if _io is not None: _io.close_files()\n");
		printf("    if _os.environ.get('PCC_ECHO_RESULT'):\n");
		printf("        print(_r, file=_sys.stderr)\n");
		printf("    _sys.exit(_r & 0xffffffff)\n");
	}
	if (sstats)
		fprintf(stderr, "cc2.python: функций %d, без pc %d, с локальным pc %d, for range %d, частей хвостов %d, диспетчеров %d\n",
		    s_stat_fns, s_stat_struct, s_stat_partial, nfor, s_stat_tails, s_stat_disp);
	return 0;
}
