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
	case 49: case 50: case 51: case 55: case 41: case 43:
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
static int inrange(Node *r, int ty);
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
#define MAXSTAT 1024
struct statobj {
	char name[64];
	long long addr;
	long long size;
	long long off;          /* текущее смещение при измерении */
};
static struct statobj sobj[MAXSTAT];
static int nsobj;
static long long static_end;

/* определённые в IR функции: их аргументы -- пары (смещение, значение);
 * всё прочее -- внешние (libc), им аргументы передаются как значения */
#define MAXFN 256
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
#define MAXEXTFN 64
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

static int stat_find(const char *name)
{
	int i;
	for (i = 0; i < nsobj; i++)
		if (strcmp(sobj[i].name, name) == 0)
			return i;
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
#define MAXACC 512
static struct { char name[64]; int w; } acc[MAXACC];
static int nacc;

static int acc_width(const char *name)
{
	int i;
	for (i = 0; i < nacc; i++)
		if (strcmp(acc[i].name, name) == 0)
			return acc[i].w;
	return 4;                               /* разумное умолчание */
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
static void note_access(const char *ln)
{
	int op, ty;
	char nm[64];
	const char *last;

	if (sscanf(ln + 2, "%d %d", &op, &ty) != 2)
		return;
	if (op != 2 && op != 4)
		return;
	/* последний токен -- имя, если оно не числовое */
	last = ln + 2;
	{
		const char *q = last, *t = last;
		while (*q) {
			if (*q == ' ' || *q == '\t') {
				if (t != q) last = t;
				t = q + 1;
			}
			q++;
		}
		if (t != q) last = t;
	}
	{
		int i = 0;
		while (*last && *last != ' ' && *last != '\t' &&
		    *last != '\n' && *last != '\r' && i < 63)
			nm[i++] = *last++;
		nm[i] = 0;
	}
	if (nm[0] == 0 || isdigit((unsigned char)nm[0]) || nm[0] == '-')
		return;
	if (nacc < MAXACC) {
		snprintf(acc[nacc].name, sizeof acc[0].name, "%s", nm);
		acc[nacc].w = objbytes(op == 2 ? ty : deref_ty(ty));
		nacc++;
	}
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
					printf("_st%d(HEAP, %lld, %lld)\n", w, a,
					    d.val);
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
	printf("W(_ld%d(HEAP, ", n);
	return 2;
}
static void emit_load_post(int ty, int k)
{
	if (k == 1) printf(")[0]");
	else if (k == 2) printf(")[0], %d)", tybits(ty));
	else printf(")");
}

/* запись rhs в объект lhs = UMUL(адрес): единственное место заворота */
static void emit_mem_store(Node *lhs, Node *rhs, int rty)
{
	long long off;
	int ty = lhs->ty;
	int n = objbytes(ty), b = tybits(ty), base = tybase(ty);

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
	int n = objbytes(ty), b = tybits(ty), base = tybase(ty);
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
	case 41: case 42: {                    /* CALL / UCALL */
		Node *args[64];
		int narg = 0, i;
		if (n->op == 41 && n->r)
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
		if (a < 0) {
			fprintf(stderr, "cc2.python: unknown static object '%s'\n",
			    n->name);
			exit(1);
		}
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
		k = emit_load_pre(n->ty);
		printf("fb-%d", mtoff[m]);
		emit_load_post(n->ty, k);
		return;
	}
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
				printf("U(");
				emit_expr(n->l, n->l->ty);
				printf(", %d)", tybits(n->l->ty));
			} else
				emit_expr(n->l, n->l->ty);
			putchar(')');
			return;
		}
		if (sb == T_FLOAT || sb == T_DOUBLE || sb == T_LDOUBLE) {
			/* float -> целое: усечение к нулю, потом заворот */
			if (is_unsigned(tb))
				printf("U(int(");
			else
				printf("W(int(");
			emit_expr(n->l, n->l->ty);
			printf("), %d)", tybits(tty));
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
			printf("U(");
			emit_expr(n->l, n->l ? n->l->ty : ty);
			printf(", %d)", tybits(tty));
			return;
		}
		/* знаковое -> более широкое знаковое: регистр уже bigint, тождество */
		if (!is_unsigned(sb) && tybits(sb) && tybits(sb) < bits) {
			emit_expr(n->l, n->l ? n->l->ty : ty);
			return;
		}
		printf("W(");
		emit_expr(n->l, n->l ? n->l->ty : ty);
		printf(", %d)", bits);
		return;
	}
	case 49: {                              /* ASSIGN внутри выражения */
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
			/* знаковое деление: как в C -- к нулю, а не вниз */
			printf(n->op == 12 ? "tdiv(" : "tmod(");
			emit_expr(n->l, ty);
			printf(", ");
			emit_expr(n->r, ty);
			putchar(')');
			return;
		}
		if (uns && (is_compare(n->op) || n->op == 19 ||
		    n->op == 12 || n->op == 13)) {
			/* точка наблюдения: смотрят на биты значения -- приводим к N.
			 * N берётся из типа самой операции. */
			printf("U(");
			emit_expr(n->l, ty);
			printf(", %d) %s U(", nb, n->op == 12 ? "//" : op);
			emit_expr(n->r, ty);
			printf(", %d)", nb);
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

static void emit_stmt(Node *n)
{
	if (!n) return;
	if (n->op == 49) {  /* ASSIGN */
		pads(12);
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
		pads(12);
		printf("pc = %lld\n", n->l ? n->l->val : n->rval);
		pads(12);
		printf("continue\n");
		return;
	}
	if (n->op == 35) {  /* CBRANCH: if cond goto label */
		pads(12);
		printf("if (");
		/* логический контекст -- точка наблюдения для беззнакового */
		if (n->l && is_unsigned(n->l->ty)) {
			printf("U(");
			emit_expr(n->l, n->l->ty);
			printf(", %d)", tybits(n->l->ty));
		} else
			emit_expr(n->l, n->l ? n->l->ty : 6);
		printf("):\n");
		pads(16);
		printf("pc = %lld\n", n->rval ? n->rval :
		       (n->r ? (n->r->name[0] ? strtoll(n->r->name, NULL, 10)
					      : n->r->val) : 0));
		pads(16);
		printf("continue\n");
		return;
	}
	/* значение без побочных эффектов -- не выдаём */
	if (n->op == 4 || n->op == 8 || n->op == 6 || n->op == 2)
		return;
	pads(12);
	emit_expr(n, n->ty);
	printf("\n");
}

/* Рантайм, вшиваемый в каждую сгенерированную программу. */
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
	printf("def _reserve(n):\n"
	       "    if n > len(HEAP):\n"
	       "        HEAP.extend(bytes(n - len(HEAP)))\n");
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
	printf("def _memset(d, c, k): HEAP[d:d+k] = bytes([c & 0xff]) * k\n");
	printf("def _putchar(c):\n"
	       "    _sys.stdout.buffer.write(bytes([c & 0xff]))\n"
	       "    return c & 0xff\n");
	printf("def _getchar():\n"
	       "    b = _sys.stdin.buffer.read(1)\n"
	       "    return b[0] if b else -1\n");
	printf("def _atoi(p):\n"
	       "    s = _cstr(p).strip()\n"
	       "    n = 0\n"
	       "    i = 1 if s[:1] == '-' else 0\n"
	       "    while i < len(s) and s[i].isdigit():\n"
	       "        n = n * 10 + int(s[i])\n"
	       "        i += 1\n"
	       "    return -n if s[:1] == '-' else n\n");
	printf("def _exit(n):\n"
	       "    _sys.stdout.buffer.flush()\n"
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
	printf("def _fmt(fmt, a):          # printf: флаги, ширина, точность, *, hh/h/l/ll/j/z/t\n"
	       "    s = _cstr(fmt)\n"
	       "    out = []\n"
	       "    ai = 0\n"
	       "    i = 0\n"
	       "    n = len(s)\n"
	       "    while i < n:\n"
	       "        c = s[i]\n"
	       "        i += 1\n"
	       "        if c != '%%':\n"
	       "            out.append(c)\n"
	       "            continue\n"
	       "        if i < n and s[i] == '%%':\n"
	       "            out.append('%%')\n"
	       "            i += 1\n"
	       "            continue\n"
	       "        fl = ''\n"
	       "        while i < n and s[i] in '-+ 0#':\n"
	       "            fl += s[i]\n"
	       "            i += 1\n"
	       "        w = ''\n"
	       "        if i < n and s[i] == '*':\n"
	       "            wv = int(a[ai]) if ai < len(a) else 0\n"
	       "            ai += 1\n"
	       "            wv = ((wv + 0x80000000) & 0xffffffff) - 0x80000000\n"
	       "            if wv < 0:\n"
	       "                fl += '-'\n"
	       "                wv = -wv\n"
	       "            w = str(wv)\n"
	       "            i += 1\n"
	       "        else:\n"
	       "            while i < n and s[i].isdigit():\n"
	       "                w += s[i]\n"
	       "                i += 1\n"
	       "        pr = None\n"
	       "        if i < n and s[i] == '.':\n"
	       "            i += 1\n"
	       "            pr = ''\n"
	       "            if i < n and s[i] == '*':\n"
	       "                pv = int(a[ai]) if ai < len(a) else 0\n"
	       "                ai += 1\n"
	       "                pv = ((pv + 0x80000000) & 0xffffffff) - 0x80000000\n"
	       "                pr = str(pv) if pv >= 0 else None\n"
	       "                i += 1\n"
	       "            else:\n"
	       "                while i < n and s[i].isdigit():\n"
	       "                    pr += s[i]\n"
	       "                    i += 1\n"
	       "                pr = pr or '0'\n"
	       "        ln = ''\n"
	       "        while i < n and s[i] in 'hlLqjzt':\n"
	       "            ln += s[i]\n"
	       "            i += 1\n"
	       "        spec = s[i] if i < n else ''\n"
	       "        i += 1\n"
	       "        v = a[ai] if ai < len(a) else 0\n"
	       "        ai += 1\n"
	       "        bits = {'hh': 8, 'h': 16, 'l': 64, 'j': 64, 'z': 64, 't': 64,\n"
	       "                'll': 64, 'q': 64, 'L': 64}.get(ln, 32)\n"
	       "        pp = '' if pr is None else '.' + pr\n"
	       "        if spec in 'di':\n"
	       "            m = (1 << bits) - 1\n"
	       "            x = int(v) & m\n"
	       "            if x >> (bits - 1):\n"
	       "                x -= 1 << bits\n"
	       "            out.append(('%%' + fl + w + pp + 'd') %% x)\n"
	       "        elif spec in 'uxXo':\n"
	       "            x = int(v) & ((1 << bits) - 1)\n"
	       "            if spec == 'o' and '#' in fl:\n"
	       "                t = ('%%' + fl.replace('#', '') + pp + 'o') %% x\n"
	       "                if not t.lstrip(' ').startswith('0'):\n"
	       "                    t = '0' + t.lstrip(' ')\n"
	       "                out.append(('%%' + ('-' if '-' in fl else '') + w + 's') %% t)\n"
	       "            elif spec in 'xX' and '#' in fl and x == 0:\n"
	       "                out.append(('%%' + fl.replace('#', '') + w + pp + spec) %% x)\n"
	       "            else:\n"
	       "                out.append(('%%' + fl + w + pp + ('d' if spec == 'u' else spec)) %% x)\n"
	       "        elif spec in 'fFeEgGaA':\n"
	       "            x = float(v)\n"
	       "            if spec in 'aA':\n"
	       "                out.append(('%%' + ('-' if '-' in fl else '') + w + 's') %% x.hex())\n"
	       "            else:\n"
	       "                out.append(('%%' + fl + w + pp + spec) %% x)\n"
	       "        elif spec == 'c':\n"
	       "            out.append(('%%' + fl.replace('0', '') + w + 's') %% chr(int(v) & 0xff))\n"
	       "        elif spec == 's':\n"
	       "            out.append(('%%' + fl.replace('0', '') + w + pp + 's') %% _cstr(int(v)))\n"
	       "        elif spec == 'p':\n"
	       "            out.append(('%%' + fl.replace('0', '') + w + 's') %% (hex(int(v)) if v else '(nil)'))\n"
	       "        elif spec == 'n':\n"
	       "            pass\n"
	       "        else:\n"
	       "            out.append('%%' + spec)\n"
	       "    return ''.join(out)\n");
	printf("def _printf(fmt, *a):\n"
	       "    _sys.stdout.buffer.write(_fmt(fmt, a).encode('latin1'))\n");
	printf("def _fprintf(f, fmt, *a):   # fprintf(stderr, ...) -- в stderr\n"
	       "    s = _fmt(fmt, a)\n"
	       "    if f == 2:\n"
	       "        _sys.stderr.write(s)\n"
	       "        _sys.stderr.flush()\n"
	       "    else:\n"
	       "        _sys.stdout.buffer.write(s.encode('latin1'))\n");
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
	       "def _snprintf(buf, n, fmt, *a):\n"
	       "    s = _fmt(fmt, a).encode('latin1')\n"
	       "    k = n - 1 if n > 0 else 0\n"
	       "    b = s[:k] + b'\\0'\n"
	       "    HEAP[buf:buf+len(b)] = b\n"
	       "    return len(s)\n"
	       "def _sprintf(buf, fmt, *a):\n"
	       "    return _snprintf(buf, 1 << 30, fmt, *a)\n"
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
	       "_files = [_sys.stdin, _sys.stdout, _sys.stderr]\n"
	       "def _fopen(name, mode):\n"
	       "    m = _cstr(mode).replace('b', '')\n"
	       "    try:\n"
	       "        x = open(_cstr(name), m)\n"
	       "    except OSError:\n"
	       "        return 0\n"
	       "    _files.append(x)\n"
	       "    return len(_files) - 1\n"
	       "def _fclose(f):\n"
	       "    if f >= 3 and _files[f]:\n"
	       "        _files[f].close()\n"
	       "        _files[f] = None\n"
	       "    return 0\n"
	       "def _fgets(buf, n, f):\n"
	       "    x = _files[f]\n"
	       "    line = x.readline()\n"
	       "    if not line:\n"
	       "        return 0\n"
	       "    if isinstance(line, str):\n"
	       "        line = line.encode('latin1', 'replace')\n"
	       "    line = line[:n-1] + b'\\0'\n"
	       "    HEAP[buf:buf+len(line)] = line\n"
	       "    return buf\n"
	       "def _fputc(c, f):\n"
	       "    c &= 0xff\n"
	       "    if f == 2:\n"
	       "        _sys.stderr.write(chr(c))\n"
	       "    elif f == 1:\n"
	       "        _sys.stdout.buffer.write(bytes([c]))\n"
	       "    else:\n"
	       "        _files[f].write(chr(c))\n"
	       "    return c\n"
	       "def _fputs(p, f):\n"
	       "    s = _cstr(p)\n"
	       "    if f == 2:\n"
	       "        _sys.stderr.write(s)\n"
	       "    elif f == 1:\n"
	       "        _sys.stdout.buffer.write(s.encode('latin1'))\n"
	       "    else:\n"
	       "        _files[f].write(s)\n"
	       "    return 0\n"
	       "def _fwrite(ptr, sz, k, f):\n"
	       "    b = bytes(HEAP[ptr:ptr+sz*k])\n"
	       "    if f == 2:\n"
	       "        _sys.stderr.write(b.decode('latin1'))\n"
	       "    elif f == 1:\n"
	       "        _sys.stdout.buffer.write(b)\n"
	       "    else:\n"
	       "        _files[f].write(b)\n"
	       "    return k\n"
	       "def _fflush(f):\n"
	       "    if f == 1:\n"
	       "        _sys.stdout.buffer.flush()\n"
	       "    elif f == 2:\n"
	       "        _sys.stderr.flush()\n"
	       "    elif f >= 3 and _files[f]:\n"
	       "        _files[f].flush()\n"
	       "    return 0\n");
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

int main(int argc, char **argv)
{
	FILE *f;
	static char buf[MAXLINE];
	char fname[256] = "";
	int retlbl = -1;
	int have_main = 0;
	int i, start;
	if (argc < 2) {
		fprintf(stderr, "usage: cc2.python <ir-file>\n");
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
		else if (lines[i][0] == '!' && ndeffn < MAXFN &&
		    sscanf(lines[i] + 2, "%*d %*d %*d %*d %*d %255s", nm) == 1)
			snprintf(deffn[ndeffn++], sizeof deffn[0], "%s", nm);
	}
	measure_statics();

	emit_runtime();

	/* собрать элементы: метки и деревья-операторы */
	for (i = 0; i < nlines; i++) {
		char *ln = lines[i];
		if (ln[0] == '!') {
			if (sscanf(ln + 2, "%*d %*d %*d %*d %*d %255s", fname) != 1)
				fname[0] = 0;
			nitems = 0;
			np = 0;
			npool = 0;      /* узлы живут только внутри функции */
			retlbl = -1;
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
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0)
					scanparams(items[k].n);
			{
				int off = ARGINIT / SZCHAR;
				for (k = 0; k < np; k++) {
					int al = talign_b(pty[k]);
					off = (off + al - 1) & ~(al - 1);
					if (poff[k] != off) {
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
				pbad[k] = 0;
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
			psize = (psize + 7) & ~7;
			/* временные со взятым адресом -- слоты ниже локалов */
			nmt = 0;
			for (k = 0; k < nitems; k++)
				if (items[k].kind == 0)
					scanmemtemps(items[k].n, (autos + 15) & ~15);
			frame = nmt ? ((autos + 15) & ~15) + 16 * nmt : autos;
			/* кадр нужен, только если к нему обращаются: под -xtemps
			 * у функции без массивов и взятых адресов его нет */
			hasframe = psize > 0 || nmt > 0;
			if (!hasframe)
				for (k = 0; k < nitems && !hasframe; k++)
					if (items[k].kind == 0 && uses_fb(items[k].n))
						hasframe = 1;
			/* выдать функцию */
			printf("\ndef %s(", fname[0] ? fname : nm);
			for (k = 0; k < np; k++)
				printf("%sp%d", k ? ", " : "", poff[k]);
			printf("):\n");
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
			printf("    pc = %d\n", nitems > 0 && items[0].kind == 1 ?
			       items[0].label : 0);
			printf("    while True:\n");
			for (start = 0; start < nitems; ) {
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
		/* как у C: код возврата main, без лишнего вывода в stdout */
		printf("\nif __name__ == \"__main__\":\n");
		if (main_pn) {
			int k;
			printf("    _argc, _argvp = _mkargv(_sys.argv)\n");
			printf("    _r = _main(");
			for (k = 0; k < main_pn; k++)
				printf("%s%s", k ? ", " : "",
				    k == 0 ? "_argc" : k == 1 ? "_argvp" : "0");
			printf(")\n");
		} else {
			printf("    _r = _main()\n");
		}
		printf("    if _os.environ.get('PCC_ECHO_RESULT'):\n");
		printf("        print(_r, file=_sys.stderr)\n");
		printf("    _sys.exit(_r & 0xffffffff)\n");
	}
	return 0;
}
