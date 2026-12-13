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

static char *lines[MAXNODE];
static int nlines;
static Node pool[MAXNODE];
static int npool;
static Item items[MAXNODE];
static int nitems;

/* параметры текущей функции: смещения от fb (положительные), ширины, типы */
static int poff[64], pw[64], pty[64], np;
#define PTY_STRUCT (-1)     /* структура по значению: в кадре, pw -- размер */
/* "$ @starg <функция> <смещение> <размер>" от cc0 (arch/python/code.c) */
static int saoff[64], sasz[64], nsa;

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
	else
		snprintf(d->sym, sizeof d->sym, "%s", tok);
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
		addparam(off, objbytes(n->ty), n->ty);
		return;
	}
	if (is_slotplus(n, &off)) {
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

/* маска ширины b как Python-литерал */
static void emit_mask(int b)
{
	int i;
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

/* обращение к объекту типа ty по адресу: печатает "VIEW[INDEX]" */
static void emit_vref(char L, int n, int ak, long long av, Node *ae, int ty)
{
	int sh = n == 1 ? 0 : n == 2 ? 1 : n == 4 ? 2 : 3, m;
	long long r;
	if (L == 'B') {                         /* байт без знака -- сам HEAP */
		printf("HEAP[");
		print_addr(ak, av, ae, ty);
		putchar(']');
		return;
	}
	if (ak == AK_CONST) { m = 16; r = av & 15; }
	else if (ak == AK_FB) { m = 16; r = (-av) & 15; }
	else aln(ae, &m, &r);
	if (n == 1 || (m >= n && !(ak == AK_EXPR && has_call(ae)))) {
		printf("_V%c%d[", L, (int)(r & (n - 1)));
		if (ak == AK_CONST) printf("%lld", av >> sh);
		else {
			if (sh) putchar('(');
			print_addr(ak, av, ae, ty);
			if (sh) printf(") >> %d", sh);
		}
		putchar(']');
		return;
	}
	{
		int q = ++qnum;
		printf("_V%c[(qa%d := ", L, q);
		print_addr(ak, av, ae, ty);
		printf(") & %d][qa%d >> %d]", n - 1, q, sh);
	}
}

/* чтение: 1 -- выведено, 0 -- нет представления (16 байт / -noviews) */
static int emit_vload(int ty, int ak, long long av, Node *ae)
{
	char L = vletter(ty, 0);
	int n = objbytes(ty), b = tybits(ty);
	if (noviews || !L) return 0;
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

	if (!noviews && L) {
		/* VIEW[INDEX] = значение (маска -- как у _stN) */
		int ak = AK_EXPR;
		long long av = 0;
		Node *ae = NULL;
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
		emit_vref(L, n, ak, av, ae, ty);
		printf(" = ");
		if (!is_float(ty)) putchar('(');
		emit_expr(rhs, rty);
		if (!is_float(ty)) {
			printf(") & ");
			if (is_pointer(ty)) printf("0xffffffffffffffff");
			else emit_mask(b);
		}
		return;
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
	emit_expr(rhs, rty);
	if (n != 16 && !is_float(ty)) {
		printf(" & ");
		if (is_pointer(ty)) printf("0xffffffffffffffff");
		else emit_mask(b);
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
		printf("_st8(HEAP, fb+%d, p%d & 0xffffffffffffffff)",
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

/* значение rhs уже лежит в диапазоне типа ty (заворот не нужен) */
static int inrange(Node *r, int ty)
{
	int po;
	if (!r)
		return 0;
	if (is_compare(r->op))
		return 1;
	switch (r->op) {
	case 4:
		if (r->name[0])
			return 0;
		if (is_unsigned(ty))
			return r->val >= 0 && (tybits(ty) >= 64 ||
			    r->val < (1LL << tybits(ty)));
		return tybits(ty) >= 64 || (r->val >= -(1LL << (tybits(ty) - 1)) &&
		    r->val < (1LL << (tybits(ty) - 1)));
	case 41: case 42:       /* своя функция: возврат завёрнут */
		return r->ty == ty && r->l && r->l->op == 4 &&
		    is_defined_fn(r->l->name);
	case 8:         /* TEMP того же типа: завёрнут при своём присваивании */
		return r->ty == ty;
	case 2:         /* глобал в Питоне: тоже */
		return r->ty == ty && gpromoted(r->name);
	case 23:        /* загрузка из памяти; параметр в переменной -- нет */
		if (r->ty != ty)
			return 0;
		return !(is_slotplus(r->l, &po) && ppromoted(po));
	case 37: {      /* SCONV: W()/U(), кроме тождества signed -> шире */
		int sb = r->l ? tybase(r->l->ty) : T_INT;
		if (r->ty != ty)
			return 0;
		if (is_unsigned(ty))
			return 1;
		if (!is_unsigned(sb) && tybits(sb) && tybits(sb) < tybits(ty))
			return inrange(r->l, r->l->ty);
		return 1;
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
		if (emit_vload(n->ty, AK_CONST, a + (long long)n->val, NULL))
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
		if (emit_vload(n->ty, AK_FB, mtoff[m], NULL))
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
		if (slotoff(n, &off) ? emit_vload(ty2, AK_FB, off, NULL)
		    : emit_vload(ty2, AK_EXPR, 0, n->l))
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
		if (is_pointer(tty)) { emit_expr(n->l, n->l ? n->l->ty : tty); return; }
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
		/* знаковое -> более широкое знаковое: регистр уже bigint, тождество */
		if (!is_unsigned(sb) && tybits(sb) && tybits(sb) < bits) {
			emit_expr(n->l, n->l ? n->l->ty : ty);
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
			/* точка наблюдения: смотрят на биты значения -- приводим к N.
			 * N берётся из типа самой операции. */
			u_open();
			emit_expr(n->l, ty);
			u_close(nb);
			printf(" %s ", n->op == 12 ? "//" : op);
			u_open();
			emit_expr(n->r, ty);
			u_close(nb);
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
		pads(ind);
		if (n->l && (n->l->op == 23 || n->l->op == 2 ||
		    (n->l->op == 8 && memtemp(n->l) >= 0))) {  /* запись в объект */
			emit_mem_store(n->l, n->r, n->ty);
			putchar('\n');
			return;
		}
		if (n->l && n->l->op == 8) {
			/* переменная: заворот по типу */
			printf("t%d = ", (int)n->l->rval);
			emit_wrapped(n->r, n->l->ty);
			printf("\n");
			return;
		} else if (n->l && n->l->op == 6) {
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
		if (n->l && is_unsigned(n->l->ty)) {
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
/* crt/stdio.py sha256:46ebd9adce988910 */
static void emit_crt(void)
{
	static const char *src[] = {
		"_CRT_SRC = '\"\"\"Memory-model-independent byte-level C stdio and printf core.\\n\\nShared single sou",
		"rce of truth for cpyast, otcc_py, and pcc.\\n\\nCompiler adapter interface (passed to Stdio or for",
		"mat_*):\\n  read_cstr(ptr) -> bytes      Read NUL-terminated C string from target memory.\\n  read",
		"_bytes(ptr, n) -> bytes  Read n raw bytes from target memory (for fwrite).\\n  write_bytes(ptr, d",
		"ata) -> None\\n                               Write raw bytes to target memory (sprintf/fgets/fre",
		"ad).\\n  on_error(msg: str) -> None   Optional fatal error hook (default: raise RuntimeError).\\n ",
		" set_errno(code: int) -> None Optional errno setter (default: no-op).\\n\"\"\"\\n\\nimport math\\nimpor",
		"t os\\nimport struct\\nimport sys\\n\\nBUF_SIZE = 65536  # \\u0447\\u0442\\u0435\\u043d\\u0438\\u0435 stdi",
		"n \\u043a\\u0443\\u0441\\u043a\\u0430\\u043c\\u0438 \\u0438 \\u0431\\u0443\\u0444\\u0435\\u0440 \\u0432 \\u0440",
		"\\u0435\\u0436\\u0438\\u043c\\u0435 capture\\nBUFSIZ = 8192     # glibc: \\u0440\\u0430\\u0437\\u043c\\u043",
		"5\\u0440 \\u0431\\u0443\\u0444\\u0435\\u0440\\u0430, \\u0435\\u0441\\u043b\\u0438 st_blksize \\u043d\\u0435 \\",
		"u0443\\u0437\\u043d\\u0430\\u0442\\u044c\\n_IOFBF, _IOLBF, _IONBF = 0, 1, 2  # \\u0440\\u0435\\u0436\\u043",
		"8\\u043c\\u044b setvbuf, \\u0437\\u043d\\u0430\\u0447\\u0435\\u043d\\u0438\\u044f glibc\\n_FMT_CACHE_MAX = ",
		"512\\n_FMT_CACHE = {}\\n\\n_S_F64_PACK = struct.Struct(\"<d\").pack\\n_S_U64_UNPACK = struct.Struct(\"<",
		"Q\").unpack\\n\\n\\ndef _default_on_error(msg):\\n    raise RuntimeError(msg)\\n\\n\\ndef _default_set_e",
		"rrno(code):\\n    return None\\n\\n\\ndef _detect_block_size():\\n    \"\"\"\\u0420\\u0430\\u0437\\u043c\\u04",
		"35\\u0440 \\u0431\\u043b\\u043e\\u043a\\u0430 stdout \\u043a\\u0430\\u043a \\u0443 glibc: st_blksize \\u043",
		"f\\u043e\\u0442\\u043e\\u043a\\u0430 (\\u043f\\u0430\\u0439\\u043f, \\u0444\\u0430\\u0439\\u043b -- 4096).\"\"\"",
		"\\n    try:\\n        bs = os.fstat(sys.stdout.fileno()).st_blksize\\n    except Exception:\\n      ",
		"  bs = 0\\n    return bs if bs and bs > 0 else BUFSIZ\\n\\n\\ndef _detect_line_buffered():\\n    try:",
		"\\n        return bool(sys.stdout.isatty())\\n    except Exception:\\n        return False\\n\\n\\ndef",
		" _hex_round_up(raw, prec, lead, frac):\\n    if prec >= len(raw):\\n        return False\\n    digi",
		"t = raw[prec]\\n    if digit < \"8\":\\n        return False\\n    if digit > \"8\" or any(c != \"0\" for",
		" c in raw[prec + 1 :]):\\n        return True\\n    if prec == 0:\\n        return (lead & 1) == 1\\",
		"n    return (int(frac[-1], 16) & 1) == 1\\n\\n\\ndef _hex_float(x, prec, alt):\\n    \"\"\"glibc %a for",
		"matter: prec < 0 is shortest exact hex; prec >= 0 rounds half to even.\"\"\"\\n    bits = _S_U64_UNP",
		"ACK(_S_F64_PACK(float(x)))[0]\\n    bexp = (bits >> 52) & 0x7FF\\n    mant = bits & ((1 << 52) - 1",
		")\\n    if bexp == 0 and mant == 0:\\n        exp = 0\\n        lead = 0\\n        raw = \"\"\\n    eli",
		"f bexp == 0:\\n        exp = -1022\\n        lead = 0\\n        raw = f\"{mant:013x}\"\\n    else:\\n  ",
		"      exp = bexp - 1023\\n        lead = 1\\n        raw = f\"{mant:013x}\"\\n    if prec < 0:\\n     ",
		"   frac = raw.rstrip(\"0\")\\n        if not frac:\\n            return f\"0x{lead:x}.p{exp:+d}\" if a",
		"lt else f\"0x{lead:x}p{exp:+d}\"\\n        return f\"0x{lead:x}.{frac}p{exp:+d}\"\\n    if prec == 0:\\",
		"n        round_up = _hex_round_up(raw, 0, lead, \"\")\\n        frac = \"\"\\n    elif len(raw) <= pre",
		"c:\\n        round_up = False\\n        frac = raw + \"0\" * (prec - len(raw))\\n    else:\\n        f",
		"rac = raw[:prec]\\n        round_up = _hex_round_up(raw, prec, lead, frac)\\n    if round_up:\\n   ",
		"     if prec == 0:\\n            lead += 1\\n        else:\\n            n = int(frac, 16) + 1\\n   ",
		"         if n >= (1 << (4 * prec)):\\n                lead += 1\\n                frac = \"0\" * pre",
		"c\\n            else:\\n                frac = f\"{n:0{prec}x}\"\\n    if prec == 0:\\n        return ",
		"f\"0x{lead:x}.p{exp:+d}\" if alt else f\"0x{lead:x}p{exp:+d}\"\\n    return f\"0x{lead:x}.{frac}p{exp:",
		"+d}\"\\n\\n\\ndef _pad_raw(raw, flags, width):\\n    if width is None or len(raw) >= width:\\n        ",
		"return raw\\n    pad = b\" \" * (width - len(raw))\\n    return raw + pad if \"-\" in flags else pad +",
		" raw\\n\\n\\ndef _pad_num_parts(prefix, body, flags, width, allow_zero):\\n    raw = (prefix + body)",
		".encode(\"latin1\")\\n    if width is None or len(raw) >= width:\\n        return raw\\n    pad = wid",
		"th - len(raw)\\n    if \"-\" in flags:\\n        return raw + b\" \" * pad\\n    if allow_zero and \"0\" ",
		"in flags:\\n        return (prefix + \"0\" * pad + body).encode(\"latin1\")\\n    return b\" \" * pad + ",
		"raw\\n\\n\\ndef parse_fmt(raw):\\n    \"\"\"Parse a C printf format (bytes or str) into a tuple of lite",
		"ral bytes and spec tuples.\\n\\n    Each element is either:\\n      - bytes: literal chunk (already",
		" unescaped for %%)\\n      - tuple: (spec, length, flags, width, prec)\\n        where width/prec ",
		"are None, int, or \\'*\\'.\\n    \"\"\"\\n    if isinstance(raw, str):\\n        raw = raw.encode(\"latin",
		"1\")\\n    parts = []\\n    lit = bytearray()\\n    i = 0\\n    n = len(raw)\\n    while i < n:\\n     ",
		"   ch = raw[i]\\n        if ch != 37:  # \\'%\\'\\n            j = raw.find(37, i)\\n            if j",
		" < 0:\\n                lit.extend(raw[i:])\\n                break\\n            lit.extend(raw[i:",
		"j])\\n            i = j\\n            continue\\n        if i + 1 >= n:\\n            lit.append(37)",
		"\\n            break\\n        if raw[i + 1] == 37:\\n            lit.append(37)\\n            i += ",
		"2\\n            continue\\n        if lit:\\n            parts.append(bytes(lit))\\n            lit.",
		"clear()\\n        j = i + 1\\n        flags = \"\"\\n        while j < n and raw[j] in b\"-+ #0\":\\n   ",
		"         c = chr(raw[j])\\n            if c not in flags:\\n                flags += c\\n          ",
		"  j += 1\\n        width = None\\n        if j < n and raw[j] == 42:  # \\'*\\'\\n            width =",
		" \"*\"\\n            j += 1\\n        else:\\n            ws = j\\n            while j < n and 48 <= r",
		"aw[j] <= 57:\\n                j += 1\\n            if j > ws:\\n                width = int(raw[ws",
		":j])\\n        prec = None\\n        if j < n and raw[j] == 46:  # \\'.\\'\\n            j += 1\\n    ",
		"        if j < n and raw[j] == 42:  # \\'*\\'\\n                prec = \"*\"\\n                j += 1\\",
		"n            else:\\n                ps = j\\n                while j < n and 48 <= raw[j] <= 57:\\",
		"n                    j += 1\\n                prec = int(raw[ps:j]) if j > ps else 0\\n        len",
		"gth = \"\"\\n        if j + 1 < n and raw[j : j + 2] in (b\"hh\", b\"ll\"):\\n            length = raw[j",
		" : j + 2].decode(\"ascii\")\\n            j += 2\\n        elif j < n and raw[j] in b\"hlLzjt\":\\n    ",
		"        length = chr(raw[j])\\n            j += 1\\n        if j >= n:\\n            parts.append((",
		"\"__trunc__\", \"\", \"\", None, None))\\n            break\\n        spec = chr(raw[j])\\n        parts.",
		"append((spec, length, flags, width, prec))\\n        i = j + 1\\n    if lit:\\n        parts.append",
		"(bytes(lit))\\n    return tuple(parts)\\n\\n\\ndef format_parsed(parsed, args, read_cstr, mlong=64, ",
		"on_error=None):\\n    \"\"\"Format arguments using a pre-parsed format tuple from parse_fmt().\"\"\"\\n ",
		"   if on_error is None:\\n        on_error = _default_on_error\\n    out = bytearray()\\n    ai = 0",
		"\\n    nargs = len(args)\\n    for item in parsed:\\n        if isinstance(item, bytes):\\n         ",
		"   out.extend(item)\\n            continue\\n        spec, length, flags, width, prec = item\\n    ",
		"    if spec == \"__trunc__\":\\n            on_error(\"truncated format string\")\\n            return",
		" bytes(out)\\n        if width == \"*\":\\n            if ai >= nargs:\\n                on_error(f\"m",
		"issing printf width argument for %{spec}\")\\n                return bytes(out)\\n            w = i",
		"nt(args[ai])\\n            ai += 1\\n            if w < 0:\\n                if \"-\" not in flags:\\n",
		"                    flags = flags + \"-\"\\n                w = -w\\n            width = w\\n        ",
		"if prec == \"*\":\\n            if ai >= nargs:\\n                on_error(f\"missing printf precisio",
		"n argument for %{spec}\")\\n                return bytes(out)\\n            pr = int(args[ai])\\n   ",
		"         ai += 1\\n            prec = None if pr < 0 else pr\\n        if ai >= nargs:\\n          ",
		"  on_error(f\"missing printf argument for %{spec}\")\\n            return bytes(out)\\n        arg =",
		" args[ai]\\n        ai += 1\\n\\n        if spec in (\"d\", \"i\"):\\n            if length == \"hh\":\\n  ",
		"              bits = 8\\n            elif length == \"h\":\\n                bits = 16\\n            ",
		"elif length in (\"ll\", \"j\"):\\n                bits = 64\\n            elif length in (\"l\", \"z\", \"t",
		"\"):\\n                bits = mlong\\n            else:\\n                bits = 32\\n            mas",
		"k = (1 << bits) - 1\\n            v = int(arg) & mask\\n            sign_bit = 1 << (bits - 1)\\n  ",
		"          if v >= sign_bit:\\n                v -= 1 << bits\\n            if v < 0:\\n            ",
		"    prefix = \"-\"\\n                av = -v\\n            elif \"+\" in flags:\\n                prefi",
		"x = \"+\"\\n                av = v\\n            elif \" \" in flags:\\n                prefix = \" \"\\n ",
		"               av = v\\n            else:\\n                prefix = \"\"\\n                av = v\\n ",
		"           if av == 0 and prec == 0:\\n                body = \"\"\\n            else:\\n            ",
		"    body = str(av)\\n                if prec is not None and len(body) < prec:\\n                 ",
		"   body = \"0\" * (prec - len(body)) + body\\n            out.extend(_pad_num_parts(prefix, body, f",
		"lags, width, allow_zero=(prec is None)))\\n        elif spec in (\"u\", \"x\", \"X\", \"o\"):\\n          ",
		"  if length == \"hh\":\\n                bits = 8\\n            elif length == \"h\":\\n               ",
		" bits = 16\\n            elif length in (\"ll\", \"j\"):\\n                bits = 64\\n            elif",
		" length in (\"l\", \"z\", \"t\"):\\n                bits = mlong\\n            else:\\n                bi",
		"ts = 32\\n            v = int(arg) & ((1 << bits) - 1)\\n            if v == 0 and prec == 0:\\n   ",
		"             body = \"0\" if (spec == \"o\" and \"#\" in flags) else \"\"\\n                prefix = \"\"\\n",
		"            else:\\n                if spec == \"u\":\\n                    body = str(v)\\n         ",
		"           prefix = \"\"\\n                elif spec == \"o\":\\n                    body = format(v, ",
		"\"o\")\\n                    prefix = \"\"\\n                    if prec is not None and len(body) < p",
		"rec:\\n                        body = \"0\" * (prec - len(body)) + body\\n                    if \"#\"",
		" in flags and (not body or body[0] != \"0\"):\\n                        body = \"0\" + body\\n        ",
		"        else:\\n                    body = format(v, \"x\" if spec == \"x\" else \"X\")\\n              ",
		"      if prec is not None and len(body) < prec:\\n                        body = \"0\" * (prec - le",
		"n(body)) + body\\n                    prefix = (\"0x\" if spec == \"x\" else \"0X\") if (\"#\" in flags a",
		"nd v != 0) else \"\"\\n                if spec == \"u\" and prec is not None and len(body) < prec:\\n ",
		"                   body = \"0\" * (prec - len(body)) + body\\n            out.extend(_pad_num_parts",
		"(prefix, body, flags, width, allow_zero=(prec is None)))\\n        elif spec == \"c\":\\n           ",
		" out.extend(_pad_raw(bytes([int(arg) & 255]), flags, width))\\n        elif spec == \"s\":\\n       ",
		"     if isinstance(arg, bytes):\\n                data = arg\\n            elif isinstance(arg, st",
		"r):\\n                data = arg.encode(\"latin1\")\\n            elif arg == 0 or arg is None:\\n   ",
		"             data = b\"(null)\" if (prec is None or prec >= 6) else b\"\"\\n            else:\\n      ",
		"          data = read_cstr(arg)\\n            if prec is not None:\\n                data = data[:",
		"prec]\\n            out.extend(_pad_raw(data, flags, width))\\n        elif spec == \"p\":\\n        ",
		"    iv = 0 if arg is None else int(arg)\\n            if iv == 0:\\n                data = b\"(nil)",
		"\"\\n            else:\\n                data = f\"0x{iv & 0xFFFFFFFFFFFFFFFF:x}\".encode(\"ascii\")\\n ",
		"           out.extend(_pad_raw(data, flags, width))\\n        elif spec in (\"f\", \"F\", \"e\", \"E\", \"",
		"g\", \"G\", \"a\", \"A\"):\\n            x = float(arg)\\n            upper = spec in (\"F\", \"E\", \"G\", \"A\"",
		")\\n            is_special = False\\n            if x != x:\\n                body = \"NAN\" if upper",
		" else \"nan\"\\n                neg = False\\n                is_special = True\\n            elif ma",
		"th.isinf(x):\\n                body = \"INF\" if upper else \"inf\"\\n                neg = x < 0\\n   ",
		"             is_special = True\\n            else:\\n                neg = x < 0 or (x == 0.0 and ",
		"math.copysign(1.0, x) < 0)\\n                ax = -x if neg else x\\n                if spec in (\"",
		"a\", \"A\"):\\n                    body = _hex_float(ax, -1 if prec is None else prec, \"#\" in flags)",
		"\\n                else:\\n                    p = 6 if prec is None else prec\\n                  ",
		"  alt = \"#\" if \"#\" in flags else \"\"\\n                    if spec in (\"f\", \"F\"):\\n               ",
		"         body = format(ax, f\"{alt}.{p}f\")\\n                    elif spec in (\"e\", \"E\"):\\n       ",
		"                 body = format(ax, f\"{alt}.{p}e\")\\n                    else:\\n                  ",
		"      gp = 1 if p == 0 else p\\n                        body = format(ax, f\"{alt}.{gp}g\")\\n      ",
		"          if upper:\\n                    body = body.upper()\\n            if neg:\\n             ",
		"   prefix = \"-\"\\n            elif \"+\" in flags:\\n                prefix = \"+\"\\n            elif ",
		"\" \" in flags:\\n                prefix = \" \"\\n            else:\\n                prefix = \"\"\\n   ",
		"         if spec in (\"a\", \"A\") and not is_special:\\n                # 0x/0X prefix stays before ",
		"0-padding\\n                prefix = prefix + body[:2]\\n                body = body[2:]\\n        ",
		"    out.extend(_pad_num_parts(prefix, body, flags, width, allow_zero=(not is_special)))\\n       ",
		" else:\\n            on_error(f\"unsupported format %{spec}\")\\n            return bytes(out)\\n    ",
		"return bytes(out)\\n\\n\\ndef format_c(fmt, args, read_cstr, mlong=64, on_error=None):\\n    \"\"\"Form",
		"at C printf call from a C pointer, bytes, or str format.\"\"\"\\n    if isinstance(fmt, bytes):\\n   ",
		"     raw = fmt\\n    elif isinstance(fmt, str):\\n        raw = fmt.encode(\"latin1\")\\n    else:\\n ",
		"       raw = read_cstr(fmt)\\n    parsed = _FMT_CACHE.get(raw)\\n    if parsed is None:\\n        p",
		"arsed = parse_fmt(raw)\\n        if len(_FMT_CACHE) >= _FMT_CACHE_MAX:\\n            _FMT_CACHE.cl",
		"ear()\\n        _FMT_CACHE[raw] = parsed\\n    return format_parsed(parsed, args, read_cstr, mlong",
		"=mlong, on_error=on_error)\\n\\n\\nclass FileObj:\\n    __slots__ = (\"kind\", \"fh\", \"eof\", \"err\", \"pu",
		"shback\")\\n\\n    def __init__(self, kind, fh=None):\\n        self.kind = kind  # \"in\" | \"out\" | \"",
		"err\" | \"file\"\\n        self.fh = fh\\n        self.eof = False\\n        self.err = False\\n       ",
		" self.pushback = []\\n\\n\\nclass Stdio:\\n    \"\"\"Byte-level C stdio engine with C-style buffering, ",
		"SIGPIPE handling, and FILE* table.\"\"\"\\n\\n    def __init__(\\n        self,\\n        read_cstr,\\n ",
		"       read_bytes,\\n        write_bytes,\\n        *,\\n        on_error=None,\\n        set_errno=",
		"None,\\n        mlong=64,\\n        line_buffered=None,\\n        capture=False,\\n        stdin_byt",
		"es=b\"\",\\n        stdin_stream=None,\\n    ):\\n        self._read_cstr = read_cstr\\n        self._",
		"read_bytes = read_bytes\\n        self._write_bytes = write_bytes\\n        self._on_error = on_er",
		"ror if on_error is not None else _default_on_error\\n        self._set_errno = set_errno if set_e",
		"rrno is not None else _default_set_errno\\n        self.mlong = 32 if mlong == 32 else 64\\n      ",
		"  self._capture = bool(capture)\\n        self._lb = _detect_line_buffered() if line_buffered is ",
		"None else bool(line_buffered)\\n        self._bs = BUF_SIZE if self._capture else _detect_block_s",
		"ize()\\n        self._out = bytearray()\\n        self.out_captured = bytearray()\\n        self.er",
		"r_captured = bytearray()\\n        self._in_buf = bytes(stdin_bytes) if stdin_bytes else b\"\"\\n   ",
		"     self._in_pos = 0\\n        self._in_len = len(self._in_buf)\\n        self._stdin_stream = st",
		"din_stream\\n        self.cstdin = 1\\n        self.stdout = 2\\n        self.stderr = 3\\n        s",
		"elf._files = {\\n            1: FileObj(\"in\"),\\n            2: FileObj(\"out\"),\\n            3: Fi",
		"leObj(\"err\"),\\n        }\\n        self._next_fid = 4\\n\\n    def set_line_buffered(self, on=True)",
		":\\n        self._lb = bool(on)\\n\\n    def reset_streams(self, *, stdin_bytes=b\"\", stdin_stream=N",
		"one, capture=None, line_buffered=None):\\n        self.close_files()\\n        self._out.clear()\\n",
		"        self.out_captured.clear()\\n        self.err_captured.clear()\\n        self._in_buf = byt",
		"es(stdin_bytes) if stdin_bytes else b\"\"\\n        self._in_pos = 0\\n        self._in_len = len(se",
		"lf._in_buf)\\n        self._stdin_stream = stdin_stream\\n        if capture is not None:\\n       ",
		"     self._capture = bool(capture)\\n        if line_buffered is not None:\\n            self._lb ",
		"= bool(line_buffered)\\n        elif not self._capture:\\n            self._lb = _detect_line_buff",
		"ered()\\n        self._bs = BUF_SIZE if self._capture else _detect_block_size()\\n        self._fi",
		"les = {\\n            1: FileObj(\"in\"),\\n            2: FileObj(\"out\"),\\n            3: FileObj(\"",
		"err\"),\\n        }\\n        self._next_fid = 4\\n\\n    def setvbuf(self, f, buf, mode, size):\\n   ",
		"     \"\"\"setvbuf: _IOFBF -- \\u0431\\u043b\\u043e\\u043a\\u0430\\u043c\\u0438 size (\\u0441 buf == NULL -",
		"- st_blksize, \\u043a\\u0430\\u043a glibc), _IOLBF -- \\u043f\\u043e\\u0441\\u0442\\u0440\\u043e\\u0447\\u0",
		"43d\\u043e,\\n        _IONBF -- \\u0431\\u0435\\u0437 \\u0431\\u0443\\u0444\\u0435\\u0440\\u0430. \\u0414\\u0",
		"435\\u0439\\u0441\\u0442\\u0432\\u0443\\u0435\\u0442 \\u043d\\u0430 stdout; stderr \\u0443 \\u043d\\u0430\\u0",
		"441 \\u0432\\u0441\\u0435\\u0433\\u0434\\u0430 \\u0431\\u0435\\u0437\\n        \\u0431\\u0443\\u0444\\u0435\\u0",
		"440\\u0430, \\u0443 \\u0444\\u0430\\u0439\\u043b\\u043e\\u0432 fopen -- \\u0431\\u0443\\u0444\\u0435\\u0440 P",
		"ython. \\u041c\\u043e\\u0436\\u043d\\u043e \\u0437\\u0432\\u0430\\u0442\\u044c \\u0438 \\u043f\\u043e\\u0441\\u",
		"043b\\u0435 \\u0432\\u044b\\u0432\\u043e\\u0434\\u0430:\\n        \\u043d\\u0430\\u043a\\u043e\\u043f\\u043b\\u",
		"0435\\u043d\\u043d\\u043e\\u0435 \\u0441\\u043d\\u0430\\u0447\\u0430\\u043b\\u0430 \\u0441\\u0431\\u0440\\u0430",
		"\\u0441\\u044b\\u0432\\u0430\\u0435\\u0442\\u0441\\u044f.\"\"\"\\n        mode = int(mode)\\n        if mode ",
		"not in (_IOFBF, _IOLBF, _IONBF):\\n            return -1\\n        fo = self._fobj(f)\\n        if ",
		"fo is None:\\n            return -1\\n        if f == 2 or fo.kind == \"out\":\\n            self.flu",
		"sh_out()\\n            if mode == _IONBF:\\n                self._lb, self._bs = False, 1\\n       ",
		"     else:\\n                self._lb = mode == _IOLBF\\n                size = int(size)\\n       ",
		"         if buf and size > 0:  # \\u043a\\u0430\\u043a glibc: \\u043f\\u0440\\u0438 buf == NULL size \\",
		"u043d\\u0435 \\u0443\\u0447\\u0438\\u0442\\u044b\\u0432\\u0430\\u0435\\u0442\\u0441\\u044f\\n                ",
		"    self._bs = size\\n                elif self._bs <= 1:\\n                    self._bs = BUF_SIZ",
		"E if self._capture else _detect_block_size()\\n        return 0\\n\\n    def setbuf(self, f, buf):\\",
		"n        return self.setvbuf(f, buf, _IOFBF if buf else _IONBF, BUFSIZ if buf else 0)\\n\\n    def",
		" setlinebuf(self, f):\\n        return self.setvbuf(f, 0, _IOLBF, 0)\\n\\n    def _fobj(self, f):\\n",
		"        if isinstance(f, int):\\n            return self._files.get(f)\\n        if isinstance(f, ",
		"FileObj):\\n            return f\\n        return None\\n\\n    def flush_out(self):\\n        out = ",
		"self._out\\n        if not out:\\n            return\\n        if self._capture:\\n            self.",
		"out_captured.extend(out)\\n            del out[:]\\n            return\\n        try:\\n            ",
		"sys.stdout.buffer.write(out)\\n            sys.stdout.buffer.flush()\\n        except BrokenPipeEr",
		"ror:\\n            del out[:]\\n            try:\\n                fd = sys.stdout.fileno()\\n      ",
		"          dn = os.open(os.devnull, os.O_WRONLY)\\n                os.dup2(dn, fd)\\n              ",
		"  os.close(dn)\\n            except Exception:\\n                pass\\n            sys.exit(141)\\n",
		"        del out[:]\\n\\n    def write_stdout(self, data):\\n        out = self._out\\n        out.ex",
		"tend(data)\\n        if (self._lb and 10 in data) or len(out) >= self._bs:\\n            self.flus",
		"h_out()\\n        return len(data)\\n\\n    def write_stderr(self, data):\\n        if self._out:\\n ",
		"           self.flush_out()\\n        if self._capture:\\n            self.err_captured.extend(dat",
		"a)\\n            return len(data)\\n        try:\\n            sys.stderr.buffer.write(data)\\n     ",
		"       sys.stderr.buffer.flush()\\n        except BrokenPipeError:\\n            pass\\n        ret",
		"urn len(data)\\n\\n    def write_stream(self, dest, data):\\n        if dest == 2:\\n            ret",
		"urn self.write_stdout(data)\\n        if dest == 3:\\n            return self.write_stderr(data)\\n",
		"        fo = self._fobj(dest)\\n        if fo is None:\\n            self._on_error(\"bad FILE*\")\\n",
		"            return 0\\n        if fo.kind == \"out\":\\n            return self.write_stdout(data)\\n",
		"        if fo.kind == \"err\":\\n            return self.write_stderr(data)\\n        if fo.kind == ",
		"\"file\" and fo.fh is not None:\\n            fo.fh.write(data)\\n            return len(data)\\n    ",
		"    self._on_error(\"bad FILE*\")\\n        return 0\\n\\n    def putchar(self, c):\\n        b = int(",
		"c) & 255\\n        out = self._out\\n        out.append(b)\\n        if (self._lb and b == 10) or l",
		"en(out) >= self._bs:\\n            self.flush_out()\\n        return b\\n\\n    def fputc(self, c, f",
		"):\\n        b = int(c) & 255\\n        if f == 2:\\n            out = self._out\\n            out.a",
		"ppend(b)\\n            if (self._lb and b == 10) or len(out) >= self._bs:\\n                self.f",
		"lush_out()\\n            return b\\n        self.write_stream(f, bytes([b]))\\n        return b\\n\\n",
		"    def puts(self, s):\\n        data = self._read_cstr(s) + b\"\\\\n\"\\n        self.write_stdout(da",
		"ta)\\n        return 0\\n\\n    def puts_lit(self, data):\\n        \"\"\"Fast path for puts(\"literal\")",
		": data already includes trailing newline.\"\"\"\\n        self.write_stdout(data)\\n        return 0\\",
		"n\\n    def fputs(self, s, f):\\n        data = self._read_cstr(s)\\n        self.write_stream(f, d",
		"ata)\\n        return 0\\n\\n    def fputs_lit(self, data, f):\\n        \"\"\"Fast path for fputs(\"lit",
		"eral\", stream).\"\"\"\\n        self.write_stream(f, data)\\n        return 0\\n\\n    def _refill_stdi",
		"n(self):\\n        if self._out:\\n            self.flush_out()\\n        stream = self._stdin_stre",
		"am\\n        if stream is None:\\n            return False\\n        read1 = getattr(stream, \"read1",
		"\", None)\\n        buf = read1(BUF_SIZE) if read1 is not None else stream.read(BUF_SIZE)\\n       ",
		" if not buf:\\n            self._stdin_stream = None\\n            self._in_buf = b\"\"\\n           ",
		" self._in_pos = 0\\n            self._in_len = 0\\n            return False\\n        self._in_buf ",
		"= buf if isinstance(buf, bytes) else bytes(buf)\\n        self._in_pos = 0\\n        self._in_len ",
		"= len(self._in_buf)\\n        return True\\n\\n    def getchar(self):\\n        pb = self._files[1].",
		"pushback\\n        if pb:\\n            return pb.pop()\\n        pos = self._in_pos\\n        if po",
		"s < self._in_len:\\n            c = self._in_buf[pos]\\n            self._in_pos = pos + 1\\n      ",
		"      return c\\n        if not self._refill_stdin():\\n            self._files[1].eof = True\\n   ",
		"         return -1\\n        c = self._in_buf[0]\\n        self._in_pos = 1\\n        return c\\n\\n ",
		"   def fgetc(self, f):\\n        if f == 1:\\n            return self.getchar()\\n        fo = self",
		"._fobj(f)\\n        if fo is None:\\n            self._on_error(\"fgetc of bad FILE\")\\n            ",
		"return -1\\n        if fo.pushback:\\n            return fo.pushback.pop()\\n        if fo.kind in ",
		"(\"in\", \"out\"):\\n            c = self.getchar()\\n            if c < 0:\\n                fo.eof = ",
		"True\\n            return c\\n        if fo.fh is None:\\n            self._on_error(\"fgetc of bad ",
		"FILE\")\\n            return -1\\n        b = fo.fh.read(1)\\n        if not b:\\n            fo.eof ",
		"= True\\n            return -1\\n        return b[0]\\n\\n    def ungetc(self, c, f):\\n        c = i",
		"nt(c)\\n        if c == -1:\\n            return -1\\n        fo = self._fobj(f)\\n        if fo is ",
		"None:\\n            return -1\\n        fo.eof = False\\n        fo.pushback.append(c & 255)\\n     ",
		"   return c & 255\\n\\n    def fgets(self, s, size, f):\\n        \"\"\"fgets: \\u0441\\u0442\\u0440\\u043",
		"e\\u043a\\u0430 \\u0446\\u0435\\u043b\\u0438\\u043a\\u043e\\u043c \\u0441\\u0440\\u0435\\u0437\\u0430\\u043c\\u0",
		"438 \\u0431\\u0443\\u0444\\u0435\\u0440\\u0430 (bytes.find / readline \\u043d\\u0430 C),\\n        \\u0430",
		" \\u043d\\u0435 \\u043f\\u043e\\u0431\\u0430\\u0439\\u0442\\u043d\\u043e \\u0447\\u0435\\u0440\\u0435\\u0437 fg",
		"etc. \\u0411\\u0430\\u0439\\u0442\\u044b \\u0438 \\u0444\\u043b\\u0430\\u0433 EOF -- \\u043a\\u0430\\u043a \\u",
		"0443 \\u043f\\u043e\\u0431\\u0430\\u0439\\u0442\\u043d\\u043e\\u0433\\u043e.\"\"\"\\n        size = int(size)\\",
		"n        if size <= 0:\\n            return 0\\n        fo = self._fobj(f)\\n        if fo is None:",
		"\\n            self._on_error(\"fgets of bad FILE\")\\n            return 0\\n        lim = size - 1\\",
		"n        out = bytearray()\\n        done = False\\n        pb = fo.pushback\\n        while pb and",
		" len(out) < lim:          # \\u0441\\u043d\\u0430\\u0447\\u0430\\u043b\\u0430 \\u0432\\u043e\\u0437\\u0432\\",
		"u0440\\u0430\\u0449\\u0451\\u043d\\u043d\\u043e\\u0435 ungetc\\n            c = pb.pop()\\n            ou",
		"t.append(c)\\n            if c == 10:\\n                done = True\\n                break\\n      ",
		"  if not done and len(out) < lim:\\n            if fo.kind == \"in\":\\n                while True:\\",
		"n                    pos, ln = self._in_pos, self._in_len\\n                    if pos >= ln:\\n  ",
		"                      if not self._refill_stdin():\\n                            fo.eof = True\\n ",
		"                           break\\n                        continue\\n                    end = po",
		"s + (lim - len(out))\\n                    if end > ln:\\n                        end = ln\\n      ",
		"              buf = self._in_buf\\n                    i = buf.find(b\"\\\\n\", pos, end)\\n          ",
		"          if i >= 0:\\n                        out += buf[pos:i + 1]\\n                        sel",
		"f._in_pos = i + 1\\n                        break\\n                    out += buf[pos:end]\\n     ",
		"               self._in_pos = end\\n                    if len(out) >= lim:\\n                    ",
		"    break\\n            elif fo.kind == \"file\" and fo.fh is not None:\\n                want = lim",
		" - len(out)\\n                line = fo.fh.readline(want)\\n                if len(line) < want an",
		"d not line.endswith(b\"\\\\n\"):\\n                    fo.eof = True\\n                out += line\\n  ",
		"          else:\\n                while len(out) < lim:\\n                    c = self.fgetc(f)\\n ",
		"                   if c < 0:\\n                        break\\n                    out.append(c)\\n",
		"                    if c == 10:\\n                        break\\n        if not out:\\n           ",
		" return 0\\n        out.append(0)\\n        self._write_bytes(s, bytes(out))\\n        return s\\n\\n",
		"    def fread(self, ptr, size, nmemb, f):\\n        size, nmemb = int(size), int(nmemb)\\n        ",
		"need = size * nmemb\\n        if need <= 0:\\n            return 0\\n        fo = self._fobj(f)\\n  ",
		"      if fo is None:\\n            self._on_error(\"fread of bad FILE\")\\n            return 0\\n   ",
		"     out = bytearray()\\n        while fo.pushback and len(out) < need:\\n            out.append(f",
		"o.pushback.pop())\\n        rem = need - len(out)\\n        if rem > 0:\\n            if fo.kind in",
		" (\"in\", \"out\"):\\n                while rem > 0:\\n                    avail = self._in_len - self",
		"._in_pos\\n                    if avail > 0:\\n                        take = rem if rem < avail e",
		"lse avail\\n                        out.extend(self._in_buf[self._in_pos : self._in_pos + take])\\",
		"n                        self._in_pos += take\\n                        rem -= take\\n            ",
		"        else:\\n                        if not self._refill_stdin():\\n                           ",
		" fo.eof = True\\n                            break\\n            elif fo.fh is not None:\\n        ",
		"        data = fo.fh.read(rem)\\n                if len(data) < rem:\\n                    fo.eof ",
		"= True\\n                out.extend(data)\\n            else:\\n                self._on_error(\"fre",
		"ad of bad FILE\")\\n        if not out:\\n            return 0\\n        self._write_bytes(ptr, byte",
		"s(out))\\n        return len(out) // size if size else 0\\n\\n    def fwrite(self, ptr, size, nmemb",
		", f):\\n        size, nmemb = int(size), int(nmemb)\\n        need = size * nmemb\\n        if need",
		" <= 0:\\n            return 0\\n        data = self._read_bytes(ptr, need)\\n        self.write_str",
		"eam(f, data)\\n        return nmemb\\n\\n    def fopen(self, path, mode):\\n        p = self._read_c",
		"str(path).decode(\"latin1\")\\n        m = self._read_cstr(mode).decode(\"latin1\")\\n        if \"b\" n",
		"ot in m:\\n            m += \"b\"\\n        try:\\n            fh = open(p, m)\\n        except OSErro",
		"r as exc:\\n            self._set_errno(exc.errno or 2)\\n            return 0\\n        fid = self",
		"._next_fid\\n        self._next_fid += 1\\n        self._files[fid] = FileObj(\"file\", fh)\\n       ",
		" return fid\\n\\n    def fclose(self, f):\\n        fo = self._fobj(f)\\n        if fo is not None a",
		"nd fo.fh is not None:\\n            fo.fh.close()\\n            fo.fh = None\\n            return 0",
		"\\n        if fo is not None and fo.kind == \"out\":\\n            self.flush_out()\\n            ret",
		"urn 0\\n        return -1\\n\\n    def fflush(self, f):\\n        if f == 0 or f is None:\\n         ",
		"   self.flush_out()\\n            for fo in self._files.values():\\n                if fo.fh is no",
		"t None:\\n                    try:\\n                        fo.fh.flush()\\n                    ex",
		"cept OSError:\\n                        pass\\n            return 0\\n        if f == 2:\\n         ",
		"   self.flush_out()\\n            return 0\\n        if f == 3:\\n            if not self._capture:",
		"\\n                try:\\n                    sys.stderr.buffer.flush()\\n                except OS",
		"Error:\\n                    pass\\n            return 0\\n        fo = self._fobj(f)\\n        if f",
		"o is not None:\\n            if fo.kind == \"out\":\\n                self.flush_out()\\n            ",
		"elif fo.fh is not None:\\n                try:\\n                    fo.fh.flush()\\n              ",
		"  except OSError as exc:\\n                    fo.err = True\\n                    self._set_errno",
		"(exc.errno or 5)\\n                    return -1\\n            return 0\\n        return -1\\n\\n    ",
		"def fseek(self, f, offset, whence):\\n        fo = self._fobj(f)\\n        if fo is None or fo.fh ",
		"is None:\\n            self._set_errno(9)\\n            return -1\\n        try:\\n            fo.fh",
		".seek(int(offset), int(whence))\\n            fo.eof = False\\n            fo.pushback.clear()\\n  ",
		"          return 0\\n        except OSError as exc:\\n            fo.err = True\\n            self.",
		"_set_errno(exc.errno or 22)\\n            return -1\\n\\n    def ftell(self, f):\\n        fo = self",
		"._fobj(f)\\n        if fo is None or fo.fh is None:\\n            self._set_errno(9)\\n            ",
		"return -1\\n        try:\\n            return int(fo.fh.tell()) - len(fo.pushback)\\n        except",
		" OSError as exc:\\n            fo.err = True\\n            self._set_errno(exc.errno or 29)\\n     ",
		"       return -1\\n\\n    def rewind(self, f):\\n        fo = self._fobj(f)\\n        if fo is not N",
		"one and fo.fh is not None:\\n            try:\\n                fo.fh.seek(0, 0)\\n                ",
		"fo.eof = False\\n                fo.err = False\\n                fo.pushback.clear()\\n           ",
		" except OSError:\\n                pass\\n        return 0\\n\\n    def feof(self, f):\\n        fo =",
		" self._fobj(f)\\n        return 1 if (fo is not None and fo.eof) else 0\\n\\n    def ferror(self, f",
		"):\\n        fo = self._fobj(f)\\n        return 1 if (fo is not None and fo.err) else 0\\n\\n    de",
		"f clearerr(self, f):\\n        fo = self._fobj(f)\\n        if fo is not None:\\n            fo.eof",
		" = False\\n            fo.err = False\\n        return 0\\n\\n    def format(self, fmt, args):\\n    ",
		"    return format_c(fmt, args, self._read_cstr, mlong=self.mlong, on_error=self._on_error)\\n\\n  ",
		"  def format_parsed(self, parsed, args):\\n        return format_parsed(parsed, args, self._read_",
		"cstr, mlong=self.mlong, on_error=self._on_error)\\n\\n    def printf(self, fmt, *args):\\n        r",
		"eturn self.write_stdout(self.format(fmt, args))\\n\\n    def printf_parsed(self, parsed, *args):\\n",
		"        return self.write_stdout(self.format_parsed(parsed, args))\\n\\n    def fprintf(self, stre",
		"am, fmt, *args):\\n        return self.write_stream(stream, self.format(fmt, args))\\n\\n    def fp",
		"rintf_parsed(self, stream, parsed, *args):\\n        return self.write_stream(stream, self.format",
		"_parsed(parsed, args))\\n\\n    def sprintf(self, dst, fmt, *args):\\n        data = self.format(fm",
		"t, args) + b\"\\\\x00\"\\n        self._write_bytes(dst, data)\\n        return len(data) - 1\\n\\n    d",
		"ef sprintf_parsed(self, dst, parsed, *args):\\n        data = self.format_parsed(parsed, args) + ",
		"b\"\\\\x00\"\\n        self._write_bytes(dst, data)\\n        return len(data) - 1\\n\\n    def snprintf",
		"(self, dst, n, fmt, *args):\\n        data = self.format(fmt, args)\\n        n = int(n)\\n        ",
		"if n <= 0:\\n            return len(data)\\n        self._write_bytes(dst, data[: n - 1] + b\"\\\\x00",
		"\")\\n        return len(data)\\n\\n    def snprintf_parsed(self, dst, n, parsed, *args):\\n        d",
		"ata = self.format_parsed(parsed, args)\\n        n = int(n)\\n        if n <= 0:\\n            retu",
		"rn len(data)\\n        self._write_bytes(dst, data[: n - 1] + b\"\\\\x00\")\\n        return len(data)",
		"\\n\\n    def close_files(self):\\n        self.flush_out()\\n        for fo in self._files.values()",
		":\\n            if fo.fh is not None:\\n                try:\\n                    fo.fh.close()\\n ",
		"               except Exception:\\n                    pass\\n                fo.fh = None\\n'\n",
		0
	};
	int i;
	for (i = 0; src[i]; i++)
		fputs(src[i], stdout);
}
/* END GENERATED CRT */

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
	printf("HEAP = bytearray(1 << 20)     # общая куча: статика, кадры, malloc\n");
	/* представления memoryview тип x сдвиг (подход cpyast): _VI = [_VI0.._VI3]
	 * и т.д.; пока они есть, bytearray не растёт -- при росте отпускаются и
	 * строятся заново, рост x1.5 (иначе пересборка на каждый malloc) */
	printf("_VSPEC = (('b', 1), ('H', 2), ('h', 2), ('I', 4), ('i', 4), ('f', 4),\n"
	       "          ('Q', 8), ('q', 8), ('d', 8))\n"
	       "_VL = {f: [] for f, _ in _VSPEC}\n"
	       "_Vb, _VH, _Vh, _VI, _Vi, _Vf, _VQ, _Vq, _Vd = (_VL[f] for f, _ in _VSPEC)\n"
	       "_VHOLD = []\n"
	       "def _vbuild():\n"
	       "    base = memoryview(HEAP)\n"
	       "    n = len(HEAP)\n"
	       "    g = globals()\n"
	       "    _VHOLD.append(base)\n"
	       "    for f, sz in _VSPEC:\n"
	       "        lst = _VL[f]\n"
	       "        lst.clear()\n"
	       "        for k in range(sz):\n"
	       "            sl = base[k:k + ((n - k) // sz) * sz]\n"
	       "            cv = sl.cast(f)\n"
	       "            _VHOLD.append(sl)\n"
	       "            _VHOLD.append(cv)\n"
	       "            lst.append(cv)\n"
	       "            g['_V%%s%%d' %% (f, k)] = cv\n"
	       "def _vrelease():\n"
	       "    g = globals()\n"
	       "    for f, sz in _VSPEC:\n"
	       "        _VL[f].clear()\n"
	       "        for k in range(sz):\n"
	       "            g.pop('_V%%s%%d' %% (f, k), None)\n"
	       "    for mv in reversed(_VHOLD):\n"
	       "        mv.release()\n"
	       "    _VHOLD.clear()\n"
	       "def _reserve(n):\n"
	       "    if n > len(HEAP):\n"
	       "        m = len(HEAP) * 3 // 2\n"
	       "        _vrelease()\n"
	       "        HEAP.extend(bytes((n if n > m else m) - len(HEAP)))\n"
	       "        _vbuild()\n"
	       "_vbuild()\n");
	printf("_asz = {}                    # размер выданного блока: free/realloc\n");
	printf("_bins = {}                   # освобождённые блоки по размеру\n");
	printf("def _alloc(n):\n"
	       "    global HP\n"
	       "    sz = (n + 7) & ~7 or 8\n"
	       "    b = _bins.get(sz)\n"
	       "    if b:\n"
	       "        p = b.pop()              # блок того же размера после free\n"
	       "    else:\n"
	       "        p = HP\n"
	       "        HP += sz\n"
	       "        if HP > len(HEAP):\n"
	       "            _reserve(HP)\n"
	       "    _asz[p] = sz\n"
	       "    return p\n");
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
	/* stdio: общее ядро crt/stdio.py (cpyast), см. emit_crt() и tools/gen_crt.py */
	emit_crt();
	printf("import types as _types\n"
	       "_crt = _types.ModuleType('crt_stdio')\n"
	       "exec(compile(_CRT_SRC, 'crt/stdio.py', 'exec'), _crt.__dict__)\n"
	       "del _CRT_SRC\n"
	       "def _rcs(p):                # адаптер ядра: C-строка -> bytes\n"
	       "    if not p:\n"
	       "        return b''\n"
	       "    e = HEAP.find(0, p)\n"
	       "    return bytes(HEAP[p:e if e >= 0 else len(HEAP)])\n"
	       "def _rby(p, n): return bytes(HEAP[p:p+n])\n"
	       "def _wby(p, d): HEAP[p:p+len(d)] = d\n"
	       "_io = _crt.Stdio(_rcs, _rby, _wby, mlong=64, stdin_stream=_sys.stdin.buffer,\n"
	       "                 line_buffered=True if _os.environ.get('PCC_LINE_BUFFERED') else None)\n"
	       "_putchar, _getchar = _io.putchar, _io.getchar\n"
	       "_putc = _fputc = _io.fputc\n"
	       "_getc = _fgetc = _io.fgetc\n"
	       "_ungetc, _puts, _fputs, _fgets = _io.ungetc, _io.puts, _io.fputs, _io.fgets\n"
	       "_fread, _fwrite, _fopen, _fclose = _io.fread, _io.fwrite, _io.fopen, _io.fclose\n"
	       "_fflush, _feof, _ferror, _clearerr = _io.fflush, _io.feof, _io.ferror, _io.clearerr\n"
	       "_fseek, _ftell, _rewind = _io.fseek, _io.ftell, _io.rewind\n"
	       "_setvbuf, _setbuf, _setlinebuf = _io.setvbuf, _io.setbuf, _io.setlinebuf\n"
	       "_printf, _fprintf = _io.printf, _io.fprintf\n"
	       "_sprintf, _snprintf = _io.sprintf, _io.snprintf\n");
	printf("_malloc = _alloc\n");
	printf("def _calloc(n, sz):\n"
	       "    p = _alloc(n * sz)\n"
	       "    HEAP[p:p+n*sz] = bytes(n * sz)\n"
	       "    return p\n");
	printf("def _free(p):\n"
	       "    sz = _asz.pop(p, 0)          # не из malloc или повторный free -- мимо\n"
	       "    if sz:\n"
	       "        _bins.setdefault(sz, []).append(p)\n");
	printf("def _memcpy(d, s, k): HEAP[d:d+k] = HEAP[s:s+k]\n");
	printf("def _stasg(d, s, k):\n    HEAP[d:d+k] = HEAP[s:s+k]\n    return d\n");
	printf("def _stv(a, k): return HEAP[a:a+k]\n");
	printf("def _memset(d, c, k): HEAP[d:d+k] = bytes([c & 0xff]) * k\n");
	printf("def _atoi(p):\n"
	       "    s = _cstr(p).strip()\n"
	       "    n = 0\n"
	       "    i = 1 if s[:1] == '-' else 0\n"
	       "    while i < len(s) and s[i].isdigit():\n"
	       "        n = n * 10 + int(s[i])\n"
	       "        i += 1\n"
	       "    return -n if s[:1] == '-' else n\n");
	printf("def _exit(n):\n"
	       "    _io.close_files()\n"
	       "    _sys.exit(n)\n");
	/* libm: math Питона с семантикой C -- NaN/inf вместо ValueError и
	 * OverflowError, floor/ceil возвращают double, а не int */
	printf("import math as _m\n"
	       "def _m1(f, ovf=None):\n"
	       "    def g(x):\n"
	       "        try:\n"
	       "            return f(x)\n"
	       "        except ValueError:\n"
	       "            return _nan\n"
	       "        except OverflowError:\n"
	       "            return ovf(x) if ovf else _inf\n"
	       "    return g\n"
	       "_sin, _cos, _tan = _m1(_m.sin), _m1(_m.cos), _m1(_m.tan)\n"
	       "_asin, _acos, _atan = _m1(_m.asin), _m1(_m.acos), _m1(_m.atan)\n"
	       "_tanh, _exp, _cosh = _m1(_m.tanh), _m1(_m.exp), _m1(_m.cosh)\n"
	       "_sinh = _m1(_m.sinh, lambda x: _copysign(_inf, x))\n"
	       "_fabs = _m.fabs\n"
	       "def _atan2(y, x): return _m.atan2(y, x)\n"
	       "def _hypot(x, y): return _m.hypot(x, y)\n"
	       "def _sqrt(x): return _nan if x < 0 or x != x else _m.sqrt(x)\n"
	       "def _mlog(f):\n"
	       "    def g(x):\n"
	       "        if x == 0: return -_inf\n"
	       "        if x < 0 or x != x: return _nan\n"
	       "        return f(x)\n"
	       "    return g\n"
	       "_log, _log10, _log2 = _mlog(_m.log), _mlog(_m.log10), _mlog(_m.log2)\n"
	       "def _floor(x): return x if x != x or x in (_inf, -_inf) else float(_m.floor(x))\n"
	       "def _ceil(x): return x if x != x or x in (_inf, -_inf) else float(_m.ceil(x))\n"
	       "def _fmod(x, y):\n"
	       "    try:\n"
	       "        return _m.fmod(x, y)\n"
	       "    except ValueError:\n"
	       "        return _nan\n"
	       "def _ldexp(x, e):\n"
	       "    try:\n"
	       "        return _m.ldexp(x, e)\n"
	       "    except OverflowError:\n"
	       "        return _copysign(_inf, x)\n"
	       "def _pow(x, y):\n"
	       "    odd = y == int(y) and int(y) %% 2 == 1 if y == y and y not in (_inf, -_inf) else False\n"
	       "    if x == 0 and y < 0:\n"
	       "        return _copysign(_inf, x) if odd else _inf\n"
	       "    try:\n"
	       "        return _m.pow(x, y)\n"
	       "    except ValueError:\n"
	       "        return _nan\n"
	       "    except OverflowError:\n"
	       "        return -_inf if x < 0 and odd else _inf\n");
	printf("def _realloc(p, n):\n"
	       "    if p == 0:\n"
	       "        return _alloc(n)\n"
	       "    old = _asz.get(p, 0)\n"
	       "    if 0 < n <= old:\n"
	       "        return p                 # влезает в свой блок\n"
	       "    q = _alloc(n)\n"
	       "    k = old if old < n else n\n"
	       "    HEAP[q:q+k] = HEAP[p:p+k]\n"
	       "    _free(p)\n"
	       "    return q\n"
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
	       "def _isdigit(c): return 48 <= c <= 57\n"
	       	       "def _sscanf(s, fmt, *a):\n"
	       "    text = _cstr(s)\n"
	       "    f = _cstr(fmt)\n"
	       "    ti = ai = got = i = 0\n"
	       "    while i < len(f):\n"
	       "        c = f[i]\n"
	       "        if c.isspace():\n"
	       "            while ti < len(text) and text[ti].isspace():\n"
	       "                ti += 1\n"
	       "            i += 1\n"
	       "            continue\n"
	       "        if c != '%%':\n"
	       "            if ti < len(text) and text[ti] == c:\n"
	       "                ti += 1\n"
	       "                i += 1\n"
	       "                continue\n"
	       "            break\n"
	       "        i += 1\n"
	       "        if i < len(f) and f[i] == '%%':\n"
	       "            if ti < len(text) and text[ti] == '%%':\n"
	       "                ti += 1\n"
	       "                i += 1\n"
	       "                continue\n"
	       "            break\n"
	       "        suppress = False\n"
	       "        if i < len(f) and f[i] == '*':\n"
	       "            suppress = True\n"
	       "            i += 1\n"
	       "        width = 0\n"
	       "        while i < len(f) and f[i].isdigit():\n"
	       "            width = width * 10 + int(f[i])\n"
	       "            i += 1\n"
	       "        nl = 0\n"
	       "        while i < len(f) and f[i] in 'hzjtL':\n"
	       "            i += 1\n"
	       "        while i < len(f) and f[i] == 'l':\n"
	       "            nl += 1\n"
	       "            i += 1\n"
	       "        spec = f[i] if i < len(f) else ''\n"
	       "        i += 1\n"
	       "        if spec not in 'c[':\n"
	       "            while ti < len(text) and text[ti].isspace():\n"
	       "                ti += 1\n"
	       "        if spec in 'dixou':\n"
	       "            j = ti\n"
	       "            lim = width or len(text)\n"
	       "            if j < len(text) and j - ti < lim and text[j] in '+-':\n"
	       "                j += 1\n"
	       "            while j < len(text) and j - ti < lim and (text[j].isdigit() or\n"
	       "                                    (spec == 'x' and text[j].lower() in 'abcdef')):\n"
	       "                j += 1\n"
	       "            if j == ti or (j == ti + 1 and text[ti] in '+-'):\n"
	       "                break\n"
	       "            if not suppress:\n"
	       "                v = int(text[ti:j], {'d': 10, 'i': 10, 'u': 10, 'o': 8, 'x': 16}[spec])\n"
	       "                if nl >= 1:             # %%ld, %%lld -- 8 байт (LP64)\n"
	       "                    _st8(HEAP, a[ai], v & 0xffffffffffffffff)\n"
	       "                else:\n"
	       "                    _st4(HEAP, a[ai], v & 0xffffffff)\n"
	       "                ai += 1\n"
	       "                got += 1\n"
	       "            ti = j\n"
	       "        elif spec == 's':\n"
	       "            j = ti\n"
	       "            lim = width or len(text)\n"
	       "            while j < len(text) and not text[j].isspace() and j - ti < lim:\n"
	       "                j += 1\n"
	       "            if j == ti:\n"
	       "                break\n"
	       "            if not suppress:\n"
	       "                b = text[ti:j].encode('latin1') + b'\\0'\n"
	       "                d = a[ai]\n"
	       "                HEAP[d:d+len(b)] = b\n"
	       "                ai += 1\n"
	       "                got += 1\n"
	       "            ti = j\n"
	       "        elif spec == 'c':\n"
	       "            if ti >= len(text):\n"
	       "                break\n"
	       "            if not suppress:\n"
	       "                HEAP[a[ai]] = ord(text[ti])\n"
	       "                ai += 1\n"
	       "                got += 1\n"
	       "            ti += 1\n"
	       "        elif spec == '[':\n"
	       "            neg = i < len(f) and f[i] == '^'\n"
	       "            if neg:\n"
	       "                i += 1\n"
	       "            st = i\n"
	       "            while i < len(f) and f[i] != ']':\n"
	       "                i += 1\n"
	       "            chars = f[st:i]\n"
	       "            i += 1\n"
	       "            j = ti\n"
	       "            lim = width or len(text)\n"
	       "            while j < len(text) and j - ti < lim and ((text[j] in chars) != neg):\n"
	       "                j += 1\n"
	       "            if j == ti:\n"
	       "                break\n"
	       "            if not suppress:\n"
	       "                b = text[ti:j].encode('latin1') + b'\\0'\n"
	       "                d = a[ai]\n"
	       "                HEAP[d:d+len(b)] = b\n"
	       "                ai += 1\n"
	       "                got += 1\n"
	       "            ti = j\n"
	       "        else:\n"
	       "            break\n"
	       "    return got\n"
	       "\n");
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
		else if (strcmp(argv[1], "-nosharedtail") == 0)
			nosharedtail = 1;
		else if (strcmp(argv[1], "-noglobals") == 0)
			noglobals = 1;          /* вся статика в HEAP */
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
		if (nlines < MAXNODE) lines[nlines++] = strdup(buf);
		else { fprintf(stderr, "cc2.python: IR too big\n"); return 1; }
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
			npool = 0;      /* узлы живут только внутри функции */
			retlbl = -1;
			continue;
		}
		if (ln[0] == '$') {
			char sfn[256];
			int so, ss;
			/* только своя функция: при инлайне строка едет в чужое тело */
			if (sscanf(ln + 1, " @starg %255s %d %d", sfn, &so, &ss) == 3 &&
			    strcmp(sfn, fname) == 0 && nsa < 64) {
				saoff[nsa] = so;
				sasz[nsa] = ss;
				nsa++;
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
			np = 0;
			for (k = 0; k < nsa; k++)
				addparam(saoff[k], sasz[k], PTY_STRUCT);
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
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0)
					pscan(items[k].n);
			/* в HEAP -- только параметры, к которым обращаются не чтением */
			for (k = 0; k < np; k++)
				if (pbad[k]) {
					int e = poff[k] + ((pw[k] + 3) & ~3);
					if (e > psize)
						psize = e;
				}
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
			hasframe = psize > 0 || nmt > 0 || nstslot > 0;
			if (!hasframe)
				for (k = 0; k < nitems && !hasframe; k++)
					if (items[k].kind == 0 && uses_fb(items[k].n))
						hasframe = 1;
			/* выдать функцию */
			printf("\ndef %s(", fname[0] ? fname : nm);
			for (k = 0; k < np; k++)
				printf("%sp%d", k ? ", " : "", poff[k]);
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
			if (hasframe) {
				printf("    global SP\n");
				/* кадр в сырой памяти: локалы ниже fb, параметры выше */
				printf("    fb = SP + %d\n", frame);
				if (psize)
					printf("    SP = fb + %d\n", psize);
				else
					printf("    SP = fb\n");
				printf("    if SP > len(HEAP): _reserve(SP)\n");
			}
			printf("    t0 = 0\n    a0 = 0\n");
			for (k = 0; k < np; k++) {
				if (!pbad[k])
					continue;
				printf("    ");
				emit_param_store(poff[k], pty[k]);
				printf("\n");
			}
			/* структурный вывод; отказ -- прежний диспетчер pc */
			if (!nostruct && emit_structured(retlbl, hasframe, frame))
				start = nitems + 1;
			else {
				ind = 12;
				printf("    pc = %d\n", nitems > 0 && items[0].kind == 1 ?
				       items[0].label : 0);
				printf("    while True:\n");
				start = 0;
			}
			for (; start < nitems; ) {
				int lab, j, next;
				Node *lastgoto = NULL;
				if (items[start].kind != 1) { start++; continue; }
				lab = items[start].label;
				next = -1;
				for (j = start + 1; j < nitems; j++)
					if (items[j].kind == 1) { next = items[j].label; break; }
				printf("        if pc == %d:\n", lab);
				if (lab == retlbl) {
					/* хвост возврата: r0 = <значение>, затем выход */
					for (j = start + 1;
					     j < nitems && items[j].kind == 0; j++)
						emit_stmt(items[j].n);
					if (hasframe)
						printf("            SP = fb - %d\n", frame);
					printf("            return a0\n");
				} else {
					for (j = start + 1;
					     j < nitems && items[j].kind == 0; j++) {
						Node *n = items[j].n;
						if (n && n->op == 54) {
							lastgoto = n;
							break;
						}
						emit_stmt(n);
					}
					if (lastgoto)
						emit_stmt(lastgoto);   /* pc = ..; continue */
					else if (j < nitems && items[j].kind == 1) {
						/* провал в следующий сегмент: он идёт сразу
						 * за этим, его проверка pc сработает без
						 * нового витка цикла */
						printf("            pc = %d\n", items[j].label);
					} else {
						if (next < 0)
							next = retlbl;
						printf("            pc = %d\n", next);
						printf("            continue\n");
					}
				}
				{
					int oldstart = start;
					start = j;
					if (j == oldstart) break; /* нет прогресса */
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
	printf("HP = SP + (1 << 22)\n");
	printf("_reserve(HP)                  # статика + стек\n");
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
		printf("        _io.close_files()\n");
		printf("    if _os.environ.get('PCC_ECHO_RESULT'):\n");
		printf("        print(_r, file=_sys.stderr)\n");
		printf("    _sys.exit(_r & 0xffffffff)\n");
	}
	if (sstats)
		fprintf(stderr, "cc2.python: функций %d, без pc %d, с локальным pc %d, for range %d, частей хвостов %d, диспетчеров %d\n",
		    s_stat_fns, s_stat_struct, s_stat_partial, nfor, s_stat_tails, s_stat_disp);
	return 0;
}
