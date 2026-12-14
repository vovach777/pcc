/*
 * Структурный вывод функции: граф базовых блоков -> while/if/break/continue
 * вместо диспетчера "pc = N; while True: if pc == N: ...".
 *
 * Подключается из cc2.python.c (#include). Алгоритм -- по прототипу Аргона
 * (консультация pcc_structuring_v1): регионы по постдоминаторам, натуральные
 * циклы, вклейка коротких хвостов возврата, свёртка && / || из пустых блоков,
 * дублирование малых общих хвостов, локальный диспетчер "pc" только для
 * несводимых кусков. Всё, что не доказано, -- отказ: функция выводится
 * прежним диспетчером целиком.
 *
 * Циклы -- "while True: ... if cond: break", а не "while cond:" (CPython 3.11
 * не прогревает функцию на POP_JUMP_BACKWARD_IF_TRUE). Счётные int-циклы --
 * "for i in range(a, n): ... else: i = max(a, n)" (значение i после цикла как в C).
 * Отрицание условия -- всегда "not (...)": на NaN !(a < b) != (a >= b).
 */

static int s_stat_tails, s_stat_disp;   /* хвостов частями; локальных диспетчеров */        /* общих хвостов через "if pc == e" */
static int nosharedtail;        /* -nosharedtail: такие хвосты -- диспетчером */

/* ---------- блоки ---------- */

enum { TR_NONE, TR_RET, TR_GOTO, TR_BR };

struct sblk {
	int s0, ns;     /* операторы: spool[s0 .. s0+ns) */
	int term;
	int c;          /* условие (номер в cnd[]) для TR_BR */
	int t, f;       /* преемники: TR_GOTO -- t; TR_BR -- t (истина), f */
	int alive;
	int ord;        /* порядок в IR: обратное ребро -- в блок не позже себя */
	int hdr;        /* цель обратного ребра: заголовок цикла, не сливать */
};

/* условие: лист (узел CBRANCH->l), not, and, or */
enum { CK_LEAF, CK_NOT, CK_AND, CK_OR };
struct scnd { int k; Node *n; int a, b; };

static struct sblk *sb;
static int nsb, sbcap;
static Node **spool;
static int nspool, spoolcap;
static struct scnd *cnd;
static int ncnd, cndcap;
static int sentry, sfail, s_hasframe, s_frame, s_curord;
static int *spred_cnt;

static int s_newcnd(int k, Node *n, int a, int b)
{
	if (ncnd >= cndcap) { sfail = 1; return 0; }
	cnd[ncnd].k = k; cnd[ncnd].n = n; cnd[ncnd].a = a; cnd[ncnd].b = b;
	return ncnd++;
}

static int s_newblk(void)
{
	if (nsb >= sbcap) { sfail = 1; return 0; }
	memset(&sb[nsb], 0, sizeof sb[0]);
	sb[nsb].s0 = nspool;
	sb[nsb].alive = 1;
	sb[nsb].t = sb[nsb].f = -1;
	sb[nsb].ord = s_curord;
	return nsb++;
}

/* добавить оператор в конец блока b: диапазон должен лежать в конце spool */
static void s_addstmt(int b, Node *n)
{
	if (nspool >= spoolcap) { sfail = 1; return; }
	if (sb[b].s0 + sb[b].ns != nspool) {
		/* блок не последний -- перенести его операторы в конец */
		int i, s0 = nspool;
		if (nspool + sb[b].ns + 1 > spoolcap) { sfail = 1; return; }
		for (i = 0; i < sb[b].ns; i++)
			spool[nspool++] = spool[sb[b].s0 + i];
		sb[b].s0 = s0;
	}
	spool[nspool++] = n;
	sb[b].ns++;
}

static void s_append(int b, int from)
{
	int i, n = sb[from].ns, s0 = sb[from].s0;
	for (i = 0; i < n && !sfail; i++)
		s_addstmt(b, spool[s0 + i]);
}

/* ---------- метка -> блок ---------- */

static int *lmap_key, *lmap_val, lmap_cap;

static void lmap_put(int lab, int b)
{
	unsigned h = ((unsigned)lab * 2654435761u) & (lmap_cap - 1);
	while (lmap_key[h] != -1 && lmap_key[h] != lab)
		h = (h + 1) & (lmap_cap - 1);
	lmap_key[h] = lab;
	lmap_val[h] = b;
}

static int lmap_get(int lab)
{
	unsigned h = ((unsigned)lab * 2654435761u) & (lmap_cap - 1);
	while (lmap_key[h] != -1) {
		if (lmap_key[h] == lab)
			return lmap_val[h];
		h = (h + 1) & (lmap_cap - 1);
	}
	return -1;
}

/* ---------- множества блоков (битовые) ---------- */

typedef unsigned long long sword;
static int snw;                 /* слов на множество: блоки + EXIT */
#define SEXIT (nsb)             /* фиктивный выход для постдоминаторов */

struct schunk { struct schunk *next; int used, cap; sword w[1]; };
static struct schunk *sarena;

static sword *set_new(void)
{
	sword *p;
	int i;
	if (!sarena || sarena->used + snw > sarena->cap) {
		int cap = 65536;
		struct schunk *c;
		if (cap < snw * 4) cap = snw * 4;
		c = malloc(sizeof(struct schunk) + (cap - 1) * sizeof(sword));
		if (!c) { sfail = 1; return NULL; }
		c->next = sarena; c->used = 0; c->cap = cap;
		sarena = c;
	}
	p = sarena->w + sarena->used;
	sarena->used += snw;
	for (i = 0; i < snw; i++) p[i] = 0;
	return p;
}

static void sarena_free(void)
{
	while (sarena) {
		struct schunk *n = sarena->next;
		free(sarena);
		sarena = n;
	}
}

#define SHAS(s, i)  (((s)[(i) >> 6] >> ((i) & 63)) & 1)
#define SADD(s, i)  ((s)[(i) >> 6] |= (sword)1 << ((i) & 63))
#define SDEL(s, i)  ((s)[(i) >> 6] &= ~((sword)1 << ((i) & 63)))

static sword *set_copy(sword *a)
{
	sword *p = set_new();
	int i;
	if (!p) return NULL;
	for (i = 0; i < snw; i++) p[i] = a[i];
	return p;
}
static int set_empty(sword *a)
{
	int i;
	for (i = 0; i < snw; i++) if (a[i]) return 0;
	return 1;
}
static int set_count(sword *a)
{
	int i, n = 0;
	for (i = 0; i < snw; i++) {
		sword x = a[i];
		while (x) { x &= x - 1; n++; }
	}
	return n;
}
static int set_eq(sword *a, sword *b)
{
	int i;
	for (i = 0; i < snw; i++) if (a[i] != b[i]) return 0;
	return 1;
}

static int s_nsucc(int u, int *out)
{
	struct sblk *b = &sb[u];
	if (b->term == TR_GOTO) { out[0] = b->t; return 1; }
	if (b->term == TR_BR) {
		out[0] = b->t;
		if (b->f == b->t) return 1;
		out[1] = b->f;
		return 2;
	}
	return 0;
}

/* достижимое из start по узлам allowed */
static int *sstk;
static sword *reach_in(int start, sword *allowed)
{
	sword *vis = set_new();
	int sp = 0, sc[2], k, n;
	if (!vis) return NULL;
	if (start < 0 || start >= nsb || !SHAS(allowed, start)) return vis;
	sstk[sp++] = start;
	SADD(vis, start);
	while (sp > 0) {
		int u = sstk[--sp];
		n = s_nsucc(u, sc);
		for (k = 0; k < n; k++) {
			int v = sc[k];
			if (v >= 0 && v < nsb && SHAS(allowed, v) && !SHAS(vis, v)) {
				SADD(vis, v);
				sstk[sp++] = v;
			}
		}
	}
	return vis;
}

/* отметка арены: временные множества (постдоминаторы) отдаются назад */
struct smark { struct schunk *c; int used; };
static void set_mark(struct smark *m)
{
	m->c = sarena;
	m->used = sarena ? sarena->used : 0;
}
static void set_release(struct smark *m)
{
	while (sarena && sarena != m->c) {
		struct schunk *n = sarena->next;
		free(sarena);
		sarena = n;
	}
	if (sarena) sarena->used = m->used;
}

/*
 * Ближайшая общая постдоминанта преемников s[0..ns) внутри nodes (рёбра
 * наружу -- в EXIT). Преемник вне nodes даёт {EXIT}. -1 -- нет такой
 * (только EXIT). Для ветвления cur это ipdom(cur).
 */
static int s_merge(int *s, int ns, sword *nodes)
{
	struct smark mk;
	sword **pd, *tmp, *com;
	int *lst, nl = 0, i, k, changed, best = -1, bestn = -1, w;
	lst = malloc((nsb + 1) * sizeof(int));
	pd = malloc((nsb + 1) * sizeof(sword *));
	if (!lst || !pd) { sfail = 1; free(lst); free(pd); return -1; }
	set_mark(&mk);
	for (i = 0; i < nsb; i++)
		if (SHAS(nodes, i))
			lst[nl++] = i;
	for (i = 0; i <= nsb; i++) pd[i] = NULL;
	pd[SEXIT] = set_new();
	tmp = set_new();
	com = set_new();
	if (sfail) goto done;
	SADD(pd[SEXIT], SEXIT);
	for (i = 0; i < nl; i++) {
		pd[lst[i]] = set_copy(nodes);
		if (sfail) goto done;
		SADD(pd[lst[i]], SEXIT);
	}
	do {
		changed = 0;
		for (i = nl - 1; i >= 0; i--) {
			int x = lst[i], sc[2], n;
			n = s_nsucc(x, sc);
			for (w = 0; w < snw; w++) tmp[w] = ~(sword)0;
			if (n == 0)
				for (w = 0; w < snw; w++) tmp[w] &= pd[SEXIT][w];
			for (k = 0; k < n; k++) {
				int v = sc[k];
				sword *pv = (v >= 0 && v < nsb && SHAS(nodes, v)) ? pd[v] : pd[SEXIT];
				for (w = 0; w < snw; w++) tmp[w] &= pv[w];
			}
			SADD(tmp, x);
			if (!set_eq(tmp, pd[x])) {
				for (w = 0; w < snw; w++) pd[x][w] = tmp[w];
				changed = 1;
			}
		}
	} while (changed);
	for (w = 0; w < snw; w++) com[w] = ~(sword)0;
	for (k = 0; k < ns; k++) {
		int v = s[k];
		sword *pv = (v >= 0 && v < nsb && SHAS(nodes, v)) ? pd[v] : pd[SEXIT];
		for (w = 0; w < snw; w++) com[w] &= pv[w];
	}
	/* ближайшая: у неё самое большое множество постдоминант */
	for (i = 0; i < nsb; i++) {
		int c;
		if (!SHAS(com, i) || !pd[i]) continue;
		c = set_count(pd[i]);
		if (c > bestn) { bestn = c; best = i; }
	}
done:
	set_release(&mk);
	free(lst);
	free(pd);
	return best;
}

/* есть ли цикл в подграфе nodes */
static int s_has_cycle(sword *nodes)
{
	int *color = calloc(nsb + 1, sizeof(int)), *it = malloc((nsb + 1) * sizeof(int));
	int i, sp, cyc = 0;
	if (!color || !it) { sfail = 1; free(color); free(it); return 1; }
	for (i = 0; i < nsb && !cyc; i++) {
		if (!SHAS(nodes, i) || color[i]) continue;
		sp = 0;
		sstk[sp] = i; it[sp] = 0; sp++;
		color[i] = 1;
		while (sp > 0 && !cyc) {
			int u = sstk[sp - 1], sc[2], n = s_nsucc(u, sc);
			if (it[sp - 1] < n) {
				int v = sc[it[sp - 1]++];
				if (v < 0 || v >= nsb || !SHAS(nodes, v)) continue;
				if (color[v] == 1) { cyc = 1; break; }
				if (color[v] == 0) {
					color[v] = 1;
					sstk[sp] = v; it[sp] = 0; sp++;
				}
			} else {
				color[u] = 2;
				sp--;
			}
		}
	}
	free(color);
	free(it);
	return cyc;
}

/* ---------- структурное дерево ---------- */

enum { SN_STMT, SN_RET, SN_IF, SN_LOOP, SN_FOR, SN_BREAK, SN_CONT,
       SN_SETPC, SN_PCIF, SN_SETPCC, SN_EVAL };

struct snode {
	int k;
	Node *n;        /* SN_STMT: оператор; SN_FOR: предел */
	int c;          /* условие: SN_IF, SN_SETPCC */
	int a, b;       /* дети: тело / иначе (головы списков) */
	int next;
	int v, v2;      /* SN_SETPC/SN_PCIF: значение pc; SN_SETPCC: t, f;
	                   SN_FOR: v -- номер временной, v2 -- начало */
	int ty;         /* SN_FOR: тип счётчика */
};

static struct snode *sn;
static int nsn, sncap;

struct slist { int h, t; };

static int sn_new(int k)
{
	if (nsn >= sncap) { sfail = 1; return 0; }
	memset(&sn[nsn], 0, sizeof sn[0]);
	sn[nsn].k = k;
	sn[nsn].a = sn[nsn].b = sn[nsn].next = -1;
	return nsn++;
}

static void sl_init(struct slist *l) { l->h = l->t = -1; }

static void sl_add(struct slist *l, int x)
{
	if (sfail) return;
	sn[x].next = -1;
	if (l->h < 0) l->h = x; else sn[l->t].next = x;
	l->t = x;
}

static void sl_stmts(struct slist *l, int b)
{
	int i;
	for (i = 0; i < sb[b].ns && !sfail; i++) {
		Node *n = spool[sb[b].s0 + i];
		int x = sn_new(n->op == -1 ? SN_EVAL : SN_STMT);
		if (sfail) return;
		sn[x].n = n;
		sn[x].c = (int)n->val;
		sl_add(l, x);
	}
}

static void sl_simple(struct slist *l, int k, int v)
{
	int x = sn_new(k);
	if (sfail) return;
	sn[x].v = v;
	sl_add(l, x);
}

/* хвост возврата, который вклеиваем вместо перехода */
static int s_inl_ret(int b)
{
	return b >= 0 && b < nsb && sb[b].alive && sb[b].term == TR_RET &&
	    sb[b].ns <= 6;
}

static void sl_ret(struct slist *l, int b)
{
	sl_stmts(l, b);
	sl_simple(l, SN_RET, 0);
}

static int s_neg(int c)
{
	if (cnd[c].k == CK_NOT)
		return cnd[c].a;
	return s_newcnd(CK_NOT, NULL, c, 0);
}

static void sl_if(struct slist *l, int c, struct slist *th, struct slist *el)
{
	int x;
	if (th->h < 0 && (!el || el->h < 0)) {
		/* обе ветви пусты: условие всё равно вычислить (побочные эффекты) */
		x = sn_new(SN_EVAL);
		if (sfail) return;
		sn[x].c = c;
		sl_add(l, x);
		return;
	}
	if (th->h < 0) {            /* только иначе: if not c */
		x = sn_new(SN_IF);
		if (sfail) return;
		sn[x].c = s_neg(c);
		sn[x].a = el->h;
		sl_add(l, x);
		return;
	}
	x = sn_new(SN_IF);
	if (sfail) return;
	sn[x].c = c;
	sn[x].a = th->h;
	sn[x].b = el ? el->h : -1;
	sl_add(l, x);
}

/* контекст выхода из региона: куда ведут continue / break / диспетчер */
struct sctx {
	sword *stop;
	int cont, brk;
	int disp;       /* 1 -- выход через "pc = X; break" */
	sword *flag;    /* стопы, при выходе в которые ставится pc = X (общий
	                 * хвост ветвей: после if -- "if pc == X: хвост") */
};

static int s_in(sword *s, int b) { return b >= 0 && b < nsb && SHAS(s, b); }

static int s_flagged(struct sctx *cx, int v)
{
	return cx->flag && v >= 0 && v < nsb && SHAS(cx->flag, v);
}

/* выход в стоп: провал; помеченный -- сперва pc = X */
static void s_stop_exit(int v, struct sctx *cx, struct slist *out)
{
	if (s_flagged(cx, v))
		sl_simple(out, SN_SETPC, v);
}

/* стопы среди v[0..n): допустим один непомеченный (в него -- провал с
 * любым pc), помеченные различает pc, который уже выставлен */
static int s_stops_ok(int *v, int n, struct sctx *cx)
{
	int i, plain = 0;
	for (i = 0; i < n; i++)
		if (s_in(cx->stop, v[i]) && !s_flagged(cx, v[i]))
			plain++;
	return plain <= 1;
}


static void s_region(int entry, sword *nodes, struct sctx *cx, struct slist *out);
static void s_dispatcher(sword *nodes, int *xo, int nxo, struct sctx *cx, struct slist *out);

/* переход за пределы региона (не в узел nodes) */
static void s_jump_out(int v, struct sctx *cx, struct slist *out)
{
	if (s_in(cx->stop, v)) {
		s_stop_exit(v, cx, out);
		return;
	}
	if (v == cx->cont) { sl_simple(out, SN_CONT, 0); return; }
	if (v == cx->brk) { sl_simple(out, SN_BREAK, 0); return; }
	if (s_inl_ret(v)) { sl_ret(out, v); return; }
	if (cx->disp) {
		sl_simple(out, SN_SETPC, v);
		sl_simple(out, SN_BREAK, 0);
		return;
	}
	sfail = 1;
}

#define MAXTE 64

/* части подграфа sh по входам: R[i] -- достижимое из E[i] в обход других
 * входов; узел, общий двум частям, сам становится входом; ord -- порядок,
 * в котором часть ведёт лишь во входы позже себя */
struct sparts {
	int E[MAXTE], ord[MAXTE], n;
	sword *R[MAXTE], *ent;
};

static int s_parts_plan(int *E0, int nE0, sword *sh, struct sparts *P)
{
	int i, j, u, w, grew;
	sword *allow;
	P->n = 0;
	P->ent = set_new();
	allow = set_new();
	if (sfail) return 0;
	for (i = 0; i < nE0; i++)
		if (s_in(sh, E0[i]) && !SHAS(P->ent, E0[i])) {
			if (P->n >= MAXTE) return 0;
			SADD(P->ent, E0[i]);
			P->E[P->n++] = E0[i];
		}
	do {
		grew = 0;
		for (i = 0; i < P->n && !sfail; i++) {
			for (w = 0; w < snw; w++) allow[w] = sh[w] & ~P->ent[w];
			SADD(allow, P->E[i]);
			P->R[i] = reach_in(P->E[i], allow);
		}
		if (sfail) return 0;
		for (i = 0; i < P->n && !grew; i++)
			for (j = i + 1; j < P->n && !grew; j++)
				for (u = 0; u < nsb && !grew; u++) {
					int p, s2[2], k2, k, front = 1;
					if (!SHAS(P->R[i], u) || !SHAS(P->R[j], u) || SHAS(P->ent, u))
						continue;
					/* фронт пересечения: ни один предок не в нём */
					for (p = 0; p < nsb && front; p++) {
						if (!SHAS(P->R[i], p) || !SHAS(P->R[j], p)) continue;
						k2 = s_nsucc(p, s2);
						for (k = 0; k < k2; k++)
							if (s2[k] == u && !SHAS(P->ent, p)) front = 0;
					}
					if (!front) continue;
					if (P->n >= MAXTE) return 0;
					SADD(P->ent, u);
					P->E[P->n++] = u;
					grew = 1;
				}
	} while (grew);
	{
		int indeg[MAXTE], q, n = 0;
		char adj[MAXTE][MAXTE];
		memset(adj, 0, sizeof adj);
		for (i = 0; i < P->n; i++) indeg[i] = 0;
		for (i = 0; i < P->n; i++)
			for (u = 0; u < nsb; u++) {
				int s2[2], k2, k;
				if (!SHAS(P->R[i], u)) continue;
				k2 = s_nsucc(u, s2);
				for (k = 0; k < k2; k++)
					for (j = 0; j < P->n; j++)
						if (j != i && s2[k] == P->E[j] && !adj[i][j]) {
							adj[i][j] = 1;
							indeg[j]++;
						}
			}
		while (n < P->n) {
			for (q = 0; q < P->n; q++)
				if (indeg[q] == 0) break;
			if (q == P->n) return 0;        /* цикл между частями */
			P->ord[n++] = q;
			indeg[q] = -1;
			for (j = 0; j < P->n; j++)
				if (adj[q][j]) indeg[j]--;
		}
	}
	return 1;
}

/* "if pc == e: часть e" по порядку; стопы -- stop2 и входы дальше (помечены) */
static void s_parts_emit(struct sparts *P, sword *stop2, struct sctx *cx, struct slist *out)
{
	int i, j, x;
	struct sctx bx;
	bx.cont = cx->cont; bx.brk = cx->brk; bx.disp = cx->disp;
	for (i = 0; i < P->n && !sfail; i++) {
		int k = P->ord[i];
		struct slist el;
		sword *st4 = set_copy(stop2), *fl4 = cx->flag ? set_copy(cx->flag) : set_new();
		if (sfail) return;
		for (j = i + 1; j < P->n; j++) {
			SADD(st4, P->E[P->ord[j]]);
			SADD(fl4, P->E[P->ord[j]]);
		}
		bx.stop = st4; bx.flag = fl4;
		sl_init(&el);
		s_region(P->E[k], P->R[k], &bx, &el);
		if (sfail) return;
		x = sn_new(SN_PCIF);
		if (sfail) return;
		sn[x].v = P->E[k];
		sn[x].a = el.h;
		sl_add(out, x);
		s_stat_tails++;
	}
}

/* общий хвост sh ветвей t/f; 1 -- выдан, 0 -- не подходит (диспетчер) */
static int s_tails(int c, int t, int f, sword *tr, sword *fr,
    sword *sh, sword *stop2, struct sctx *cx, struct slist *out)
{
	int E0[MAXTE], nE0 = 0, u, j, w;
	struct sparts P;
	struct sctx bx;
	struct slist tlist, flist;
	sword *fl2, *st3, *tr2, *fr2;

	/* входы: цели рёбер снаружи sh */
	for (u = 0; u < nsb; u++) {
		int s2[2], k2, k, dup;
		if (!sb[u].alive || SHAS(sh, u)) continue;
		k2 = s_nsucc(u, s2);
		for (j = 0; j < k2; j++) {
			if (!s_in(sh, s2[j])) continue;
			dup = 0;
			for (k = 0; k < nE0; k++) if (E0[k] == s2[j]) dup = 1;
			if (dup) continue;
			if (nE0 >= MAXTE) return 0;
			E0[nE0++] = s2[j];
		}
	}
	if (!s_parts_plan(E0, nE0, sh, &P))
		return 0;
	/* ветви: стопы -- внешние, слияние и все входы (помечены) */
	fl2 = cx->flag ? set_copy(cx->flag) : set_new();
	st3 = set_copy(stop2);
	tr2 = set_copy(tr);
	fr2 = set_copy(fr);
	if (sfail) return 0;
	for (w = 0; w < snw; w++) {
		fl2[w] |= P.ent[w];
		st3[w] |= P.ent[w];
		tr2[w] &= ~sh[w];
		fr2[w] &= ~sh[w];
	}
	bx.cont = cx->cont; bx.brk = cx->brk; bx.disp = cx->disp;
	bx.stop = st3; bx.flag = fl2;
	sl_simple(out, SN_SETPC, -1);   /* старое pc не должно совпасть со входом */
	sl_init(&tlist); sl_init(&flist);
	if (!s_in(st3, t)) s_region(t, tr2, &bx, &tlist);
	else s_stop_exit(t, &bx, &tlist);
	if (!s_in(st3, f)) s_region(f, fr2, &bx, &flist);
	else s_stop_exit(f, &bx, &flist);
	sl_if(out, c, &tlist, &flist);
	s_parts_emit(&P, stop2, cx, out);
	return 1;
}

/*
 * Ветвление "if c -> t else f" в регионе rem (узлы без самого ветвления).
 * Возвращает 1 и точку слияния *merge (+ оставшиеся узлы *rest), если
 * регион продолжается после if; 0 -- регион закончен.
 */
static int s_branch(int c, int t, int f, sword *rem, struct sctx *cx,
    struct slist *out, int *merge, sword **rest)
{
	int sc[2], m, w;
	sword *stop2, *allowed, *tr, *fr, *sh;
	struct sctx bx;
	struct slist tl, fl;
	sc[0] = t; sc[1] = f;
	m = s_merge(sc, 2, rem);
	if (sfail) return 0;
	stop2 = set_copy(cx->stop);
	allowed = set_copy(rem);
	if (sfail) return 0;
	if (m >= 0) { SADD(stop2, m); SDEL(allowed, m); }
	tr = reach_in(t, allowed);
	fr = reach_in(f, allowed);
	sh = set_copy(tr);
	if (sfail) return 0;
	for (w = 0; w < snw; w++) sh[w] &= fr[w];
	if (!set_empty(sh) && (set_count(sh) > 4 || s_has_cycle(sh))) {
		/* общий хвост: ветви -- до его входов (там pc = вход) или до
		 * слияния, потом входы по порядку: "if pc == e1: часть e1",
		 * "if pc == e2: ..." -- часть e1 может лишь провалиться в
		 * следующие входы (pc = e2). Узел, достижимый из двух частей,
		 * сам становится входом; цикл между частями -- диспетчер. */
		if (!nosharedtail && s_tails(c, t, f, tr, fr, sh, stop2, cx, out))
		{
			if (sfail || m < 0) return 0;
			*rest = set_copy(rem);
			if (sfail) return 0;
			for (w = 0; w < snw; w++) (*rest)[w] &= ~(tr[w] | fr[w]);
			*merge = m;
			return 1;
		}
		if (sfail) return 0;
	}
	if (!set_empty(sh) && (set_count(sh) > 4 || s_has_cycle(sh))) {
		/* общий хвост с несколькими входами: локальный диспетчер */
		int x = sn_new(SN_SETPCC);
		if (sfail) return 0;
		sn[x].c = c; sn[x].v = t; sn[x].v2 = f;
		sl_add(out, x);
		s_dispatcher(rem, NULL, 0, cx, out);
		return 0;
	}
	/* поля по одному: присваивание структур pcc под питон пока не копирует */
	bx.cont = cx->cont; bx.brk = cx->brk; bx.disp = cx->disp;
	bx.stop = stop2; bx.flag = cx->flag;
	sl_init(&tl); sl_init(&fl);
	if (!s_in(stop2, t))
		s_region(t, tr, &bx, &tl);
	else
		s_stop_exit(t, &bx, &tl);
	if (!s_in(stop2, f))
		s_region(f, fr, &bx, &fl);
	else
		s_stop_exit(f, &bx, &fl);
	sl_if(out, c, &tl, &fl);
	if (m < 0) return 0;
	*rest = set_copy(rem);
	if (sfail) return 0;
	for (w = 0; w < snw; w++) (*rest)[w] &= ~(tr[w] | fr[w]);
	*merge = m;
	return 1;
}

/* тело цикла с заголовком h: exit1 -- единственный выход (break),
 * disp -- выходы через "pc = X; break" */
static void s_loop_body(int h, sword *lnodes, int exit1, int disp, struct slist *out)
{
	struct sctx cx;
	sword *inner, *stop, *rest;
	struct sblk *b = &sb[h];
	int merge;
	inner = set_copy(lnodes);
	stop = set_new();
	if (sfail) return;
	SDEL(inner, h);
	SADD(stop, h);
	cx.stop = stop; cx.cont = h; cx.brk = exit1; cx.disp = disp; cx.flag = NULL;
	sl_stmts(out, h);
	if (b->term == TR_RET) {
		sl_simple(out, SN_RET, 0);
		return;
	}
	if (b->term == TR_GOTO) {
		if (b->t != h)
			s_region(b->t, inner, &cx, out);
		return;
	}
	if (exit1 >= 0 && b->t == exit1 && s_in(inner, b->f)) {
		struct slist bl;
		sl_init(&bl);
		sl_simple(&bl, SN_BREAK, 0);
		sl_if(out, b->c, &bl, NULL);
		s_region(b->f, inner, &cx, out);
		return;
	}
	if (exit1 >= 0 && b->f == exit1 && s_in(inner, b->t)) {
		struct slist bl;
		sl_init(&bl);
		sl_simple(&bl, SN_BREAK, 0);
		sl_if(out, s_neg(b->c), &bl, NULL);
		s_region(b->t, inner, &cx, out);
		return;
	}
	if (s_branch(b->c, b->t, b->f, inner, &cx, out, &merge, &rest))
		s_region(merge, rest, &cx, out);
}

/* после цикла с несколькими выходами: "if pc == X: ..." по выходам */
static void s_multi_entry(int *ex, int nex, sword *nodes, struct sctx *cx, struct slist *out)
{
	int i, inside = 0, nstop = 0;
	for (i = 0; i < nex; i++) {
		if (s_in(nodes, ex[i])) inside = 1;
		if (s_in(cx->stop, ex[i])) nstop++;
	}
	(void)nstop;
	if (!s_stops_ok(ex, nex, cx)) { sfail = 1; return; }
	if (!inside) {
		for (i = 0; i < nex && !sfail; i++) {
			struct slist body;
			int x;
			if (s_in(cx->stop, ex[i])) {
				/* выход в точку слияния: управление и так туда придёт,
				 * если остальные проверки не сработают -- но только
				 * если это последний вариант; иначе явная проверка */
				sl_init(&body);
			} else {
				sl_init(&body);
				s_jump_out(ex[i], cx, &body);
			}
			if (body.h < 0) continue;
			x = sn_new(SN_PCIF);
			if (sfail) return;
			sn[x].v = ex[i];
			sn[x].a = body.h;
			sl_add(out, x);
		}
		return;
	}
	if (!nosharedtail) {
		/* pc уже = выход: внешние выходы -- проверками, внутренние --
		 * частями по порядку */
		struct sparts P;
		if (s_parts_plan(ex, nex, nodes, &P)) {
			for (i = 0; i < nex && !sfail; i++) {
				struct slist body;
				int x;
				if (s_in(nodes, ex[i]) || s_in(cx->stop, ex[i])) continue;
				sl_init(&body);
				s_jump_out(ex[i], cx, &body);
				if (body.h < 0) continue;
				x = sn_new(SN_PCIF);
				if (sfail) return;
				sn[x].v = ex[i];
				sn[x].a = body.h;
				sl_add(out, x);
			}
			s_parts_emit(&P, cx->stop, cx, out);
			return;
		}
		if (sfail) return;
	}
	s_dispatcher(nodes, ex, nex, cx, out);
}

/* локальный диспетчер: pc уже выставлен; узлы nodes; xo -- ещё возможные
 * значения pc снаружи nodes (выходы цикла, с которых в диспетчер пришли) */
static void s_dispatcher(sword *nodes, int *xo, int nxo, struct sctx *cx, struct slist *out)
{
	struct slist lb;
	int u, lp, nouts = 0, *outs;
	s_stat_disp++;
	outs = malloc((nsb + nxo + 1) * sizeof(int));
	if (!outs) { sfail = 1; return; }
	for (u = 0; u < nxo; u++) {
		int j, dup = 0;
		if (s_in(nodes, xo[u])) continue;
		for (j = 0; j < nouts; j++) if (outs[j] == xo[u]) dup = 1;
		if (!dup) outs[nouts++] = xo[u];
	}
	sl_init(&lb);
	for (u = 0; u < nsb && !sfail; u++) {
		struct slist bb;
		int x, sc[2], n, k;
		if (!SHAS(nodes, u)) continue;
		sl_init(&bb);
		sl_stmts(&bb, u);
		if (sb[u].term == TR_RET) {
			sl_simple(&bb, SN_RET, 0);
		} else if (sb[u].term == TR_GOTO) {
			sl_simple(&bb, SN_SETPC, sb[u].t);
			sl_simple(&bb, s_in(nodes, sb[u].t) ? SN_CONT : SN_BREAK, 0);
		} else {
			x = sn_new(SN_SETPCC);
			if (sfail) break;
			sn[x].c = sb[u].c; sn[x].v = sb[u].t; sn[x].v2 = sb[u].f;
			sl_add(&bb, x);
			if (s_in(nodes, sb[u].t) && s_in(nodes, sb[u].f))
				sl_simple(&bb, SN_CONT, 0);
			else if (!s_in(nodes, sb[u].t) && !s_in(nodes, sb[u].f))
				sl_simple(&bb, SN_BREAK, 0);
			else {
				/* один преемник внутри, другой снаружи */
				struct slist cl, bl;
				int y;
				sl_init(&cl); sl_init(&bl);
				sl_simple(&cl, SN_CONT, 0);
				y = sn_new(SN_PCIF);
				if (sfail) break;
				sn[y].v = s_in(nodes, sb[u].t) ? sb[u].t : sb[u].f;
				sn[y].a = cl.h;
				sl_add(&bb, y);
				sl_simple(&bb, SN_BREAK, 0);
			}
		}
		n = s_nsucc(u, sc);
		for (k = 0; k < n; k++) {
			int v = sc[k], j, dup = 0;
			if (s_in(nodes, v)) continue;
			for (j = 0; j < nouts; j++) if (outs[j] == v) dup = 1;
			if (!dup) outs[nouts++] = v;
		}
		x = sn_new(SN_PCIF);
		if (sfail) break;
		sn[x].v = u;
		sn[x].a = bb.h;
		sl_add(&lb, x);
	}
	sl_simple(&lb, SN_BREAK, 0);
	lp = sn_new(SN_LOOP);
	if (sfail) { free(outs); return; }
	sn[lp].a = lb.h;
	sl_add(out, lp);
	/* выходы диспетчера: в точку слияния -- провал, иначе явно */
	{
		int i;
		if (!s_stops_ok(outs, nouts, cx)) { sfail = 1; free(outs); return; }
		for (i = 0; i < nouts && !sfail; i++) {
			struct slist body;
			int x;
			if (s_in(cx->stop, outs[i])) continue;
			sl_init(&body);
			s_jump_out(outs[i], cx, &body);
			if (body.h < 0) continue;
			x = sn_new(SN_PCIF);
			if (sfail) break;
			sn[x].v = outs[i];
			sn[x].a = body.h;
			sl_add(out, x);
		}
	}
	free(outs);
}

/* число разных выходов цикла ln (короткие хвосты return не в счёт) */
static int s_loop_nexits(sword *ln)
{
	int u, n = 0, *ex = malloc((nsb + 1) * sizeof(int));
	if (!ex) { sfail = 1; return 0; }
	for (u = 0; u < nsb; u++) {
		int sc[2], m, k, j, dup;
		if (!SHAS(ln, u)) continue;
		m = s_nsucc(u, sc);
		for (k = 0; k < m; k++) {
			if (s_in(ln, sc[k]) || s_inl_ret(sc[k])) continue;
			dup = 0;
			for (j = 0; j < n; j++) if (ex[j] == sc[k]) dup = 1;
			if (!dup) ex[n++] = sc[k];
		}
	}
	free(ex);
	return n;
}

static void s_region(int cur, sword *nodes, struct sctx *cx, struct slist *out)
{
	sword *nd = set_copy(nodes);
	if (sfail) return;
	while (cur >= 0 && !sfail) {
		sword *sub;
		int u, nback = 0, w;
		struct sblk *b;
		if (s_in(cx->stop, cur)) { s_stop_exit(cur, cx, out); return; }
		if (cur == cx->cont) { sl_simple(out, SN_CONT, 0); return; }
		if (cur == cx->brk) { sl_simple(out, SN_BREAK, 0); return; }
		if (!s_in(nd, cur)) { s_jump_out(cur, cx, out); return; }
		sub = reach_in(cur, nd);
		if (sfail) return;
		/* обратные рёбра в cur из sub: cur -- заголовок цикла */
		for (u = 0; u < nsb; u++) {
			int sc[2], n, k;
			if (!SHAS(sub, u)) continue;
			n = s_nsucc(u, sc);
			for (k = 0; k < n; k++)
				if (sc[k] == cur) nback++;
		}
		if (nback) {
			sword *ln = set_new();
			int sp = 0, nex = 0, *ex, exit1 = -1;
			if (sfail) return;
			SADD(ln, cur);
			for (u = 0; u < nsb; u++) {
				int sc[2], n, k;
				if (!SHAS(sub, u)) continue;
				n = s_nsucc(u, sc);
				for (k = 0; k < n; k++)
					if (sc[k] == cur && !SHAS(ln, u)) {
						SADD(ln, u);
						sstk[sp++] = u;
					}
			}
			while (sp > 0) {        /* натуральный цикл: назад до заголовка */
				int x = sstk[--sp];
				for (u = 0; u < nsb; u++) {
					int sc[2], n, k;
					if (!SHAS(sub, u) || SHAS(ln, u)) continue;
					n = s_nsucc(u, sc);
					for (k = 0; k < n; k++)
						if (sc[k] == x) {
							SADD(ln, u);
							sstk[sp++] = u;
							break;
						}
				}
			}
			/* хвосты, которые из цикла уходят только в return (одним входом
			 * из цикла, без выходов наружу), -- часть тела цикла: в Python
			 * return выходит сам, иначе это лишние выходы и диспетчер */
			{
				int grew = 1;
				while (grew && !sfail && s_loop_nexits(ln) > 1) {
					grew = 0;
					for (u = 0; u < nsb && !sfail && !grew; u++) {
						int sc[2], n, k;
						if (!SHAS(ln, u)) continue;
						n = s_nsucc(u, sc);
						for (k = 0; k < n; k++) {
							int v = sc[k], x, ok = 1;
							sword *R, *allow;
							if (!s_in(sub, v) || SHAS(ln, v) || s_inl_ret(v)) continue;
							allow = set_copy(sub);
							if (sfail) return;
							for (w = 0; w < snw; w++) allow[w] &= ~ln[w];
							R = reach_in(v, allow);
							if (sfail) return;
							for (x = 0; x < nsb && ok; x++) {
								int s2[2], m, j;
								if (!SHAS(R, x)) continue;
								m = s_nsucc(x, s2);
								for (j = 0; j < m; j++)
									if (!s_in(R, s2[j])) ok = 0;   /* выход наружу */
							}
							{
								int nin = 0;    /* рёбра в R снаружи R */
								for (x = 0; x < nsb && ok; x++) {
									int s2[2], m, j;
									if (!sb[x].alive || SHAS(R, x)) continue;
									m = s_nsucc(x, s2);
									for (j = 0; j < m; j++)
										if (s_in(R, s2[j])) {
											if (!SHAS(ln, x)) ok = 0;   /* вход не из цикла */
											nin++;
										}
								}
								/* один вход: хвост встаёт в одно место тела,
								 * без общих кусков у веток */
								if (nin != 1) ok = 0;
							}
							if (!ok) continue;
							for (w = 0; w < snw; w++) ln[w] |= R[w];
							grew = 1;
							break;
						}
					}
				}
			}
			ex = malloc((nsb + 1) * sizeof(int));
			if (!ex) { sfail = 1; return; }
			for (u = 0; u < nsb; u++) {
				int sc[2], n, k, j, dup;
				if (!SHAS(ln, u)) continue;
				n = s_nsucc(u, sc);
				for (k = 0; k < n; k++) {
					int v = sc[k];
					if (s_in(ln, v) || s_inl_ret(v)) continue;
					dup = 0;
					for (j = 0; j < nex; j++) if (ex[j] == v) dup = 1;
					if (!dup) ex[nex++] = v;
				}
			}
			if (nex <= 1) {
				struct slist body;
				int lp;
				sl_init(&body);
				exit1 = nex ? ex[0] : -1;
				s_loop_body(cur, ln, exit1, 0, &body);
				lp = sn_new(SN_LOOP);
				if (sfail) { free(ex); return; }
				sn[lp].a = body.h;
				sl_add(out, lp);
				free(ex);
				if (nex == 0) return;
				for (w = 0; w < snw; w++) nd[w] = sub[w] & ~ln[w];
				cur = exit1;
				continue;
			} else {
				struct slist body;
				int lp;
				sword *rest;
				sl_init(&body);
				s_loop_body(cur, ln, -1, 1, &body);
				lp = sn_new(SN_LOOP);
				if (sfail) { free(ex); return; }
				sn[lp].a = body.h;
				sl_add(out, lp);
				rest = set_new();
				if (sfail) { free(ex); return; }
				for (w = 0; w < snw; w++) rest[w] = sub[w] & ~ln[w];
				s_multi_entry(ex, nex, rest, cx, out);
				free(ex);
				return;
			}
		}
		b = &sb[cur];
		sl_stmts(out, cur);
		if (b->term == TR_RET) { sl_simple(out, SN_RET, 0); return; }
		if (b->term == TR_GOTO) {
			SDEL(sub, cur);
			for (w = 0; w < snw; w++) nd[w] = sub[w];
			cur = b->t;
			continue;
		}
		{
			int merge;
			sword *rem = set_copy(sub), *rest;
			if (sfail) return;
			SDEL(rem, cur);
			if (!s_branch(b->c, b->t, b->f, rem, cx, out, &merge, &rest))
				return;
			for (w = 0; w < snw; w++) nd[w] = rest[w];
			cur = merge;
		}
	}
}

/* ---------- построение блоков из items[] ---------- */

static int goto_target(Node *n, int *ok)
{
	if (n->l) {
		if (n->l->op != 4 || n->l->name[0]) { *ok = 0; return 0; }
		return (int)n->l->val;
	}
	return (int)n->rval;
}

static int cbr_target(Node *n)
{
	return (int)(n->rval ? n->rval :
	    (n->r ? (n->r->name[0] ? strtoll(n->r->name, NULL, 10) : n->r->val) : 0));
}

static int s_build(int retlbl)
{
	int i, cur = -1, nlab = 0, ok = 1, retb = -1;
	for (i = 0; i < nitems; i++)
		if (items[i].kind == 1) nlab++;
	lmap_cap = 16;
	while (lmap_cap < 4 * nlab + 16) lmap_cap *= 2;
	lmap_key = malloc(lmap_cap * sizeof(int));
	lmap_val = malloc(lmap_cap * sizeof(int));
	if (!lmap_key || !lmap_val) return 0;
	for (i = 0; i < lmap_cap; i++) lmap_key[i] = -1;
	/* блоки меток -- заранее, чтобы ссылки вперёд разрешались */
	for (i = 0; i < nitems; i++)
		if (items[i].kind == 1) {
			int b;
			if (lmap_get(items[i].label) >= 0) return 0;
			b = s_newblk();
			if (sfail) return 0;
			lmap_put(items[i].label, b);
		}
	sentry = -1;
	for (i = 0; i < nitems && !sfail; i++) {
		Node *n = items[i].n;
		s_curord = i;
		if (items[i].kind == 1) {
			int b = lmap_get(items[i].label);
			sb[b].ord = i;
			if (cur >= 0 && sb[cur].term == TR_NONE) {
				if (cur == retb) sb[cur].term = TR_RET;
				else { sb[cur].term = TR_GOTO; sb[cur].t = b; }
			}
			if (sentry < 0) sentry = b;
			cur = b;
			if (items[i].label == retlbl) retb = b;
			continue;
		}
		if (cur < 0 || !n) continue;            /* мёртвый код после goto */
		if (n->op == 54) {
			int tg = goto_target(n, &ok);
			if (!ok) return 0;
			if (cur == retb) return 0;
			sb[cur].term = TR_GOTO;
			sb[cur].t = lmap_get(tg);
			if (sb[cur].t < 0) return 0;
			cur = -1;
			continue;
		}
		if (n->op == 35) {
			int tg = lmap_get(cbr_target(n)), nb;
			if (tg < 0 || cur == retb) return 0;
			nb = s_newblk();
			if (sfail) return 0;
			sb[cur].term = TR_BR;
			sb[cur].c = s_newcnd(CK_LEAF, n, 0, 0);
			sb[cur].t = tg;
			sb[cur].f = nb;
			cur = nb;
			continue;
		}
		/* значение без побочных эффектов: emit_stmt его не выводит */
		if (n->op == 4 || n->op == 8 || n->op == 6 || n->op == 2)
			continue;
		s_addstmt(cur, n);
	}
	if (sfail || sentry < 0) return 0;
	if (cur >= 0 && sb[cur].term == TR_NONE) {
		if (cur == retb) sb[cur].term = TR_RET;
		else if (retb >= 0) { sb[cur].term = TR_GOTO; sb[cur].t = retb; }
		else return 0;
	}
	for (i = 0; i < nsb; i++)
		if (sb[i].term == TR_NONE) return 0;
	/* заголовки циклов по порядку IR: пустой блок-переход, в который идёт
	 * обратное ребро, не сливаем -- иначе вложенные while(1) { while(1) {
	 * while (c) ... } } схлопываются в один заголовок и вложенность теряется */
	for (i = 0; i < nsb; i++) {
		int sc[2], n = s_nsucc(i, sc), k;
		for (k = 0; k < n; k++)
			if (sc[k] >= 0 && sb[i].ord >= sb[sc[k]].ord)
				sb[sc[k]].hdr = 1;
	}
	return 1;
}

/* ---------- упрощение графа ---------- */

static void s_preds(void)
{
	int i, sc[2], n, k;
	for (i = 0; i < nsb; i++) spred_cnt[i] = 0;
	for (i = 0; i < nsb; i++) {
		if (!sb[i].alive) continue;
		n = s_nsucc(i, sc);
		for (k = 0; k < n; k++)
			if (sc[k] >= 0) spred_cnt[sc[k]]++;
	}
}

static void s_prune(void)
{
	int i, sp = 0, sc[2], n, k;
	char *vis = calloc(nsb + 1, 1);
	if (!vis) { sfail = 1; return; }
	sstk[sp++] = sentry;
	vis[sentry] = 1;
	while (sp > 0) {
		int u = sstk[--sp];
		n = s_nsucc(u, sc);
		for (k = 0; k < n; k++)
			if (!vis[sc[k]]) { vis[sc[k]] = 1; sstk[sp++] = sc[k]; }
	}
	for (i = 0; i < nsb; i++)
		if (!vis[i]) sb[i].alive = 0;
	free(vis);
}

static int s_resolve(int x)
{
	int guard = 0;
	while (sb[x].alive && sb[x].ns == 0 && sb[x].term == TR_GOTO &&
	    sb[x].t != x && !sb[x].hdr && guard++ < nsb)
		x = sb[x].t;
	return x;
}

static int s_cond_pure_leafblk(int x, int u)
{
	return x >= 0 && x != u && x != sentry && sb[x].alive &&
	    sb[x].ns == 0 && sb[x].term == TR_BR && spred_cnt[x] == 1;
}

static void s_simplify(void)
{
	int changed = 1, i, guard = 0;
	while (changed && !sfail && guard++ < 100000) {
		changed = 0;
		s_prune();
		/* 1. пустые переходы-трамплины */
		{
			int ne = s_resolve(sentry);
			if (ne != sentry) { sentry = ne; changed = 1; }
		}
		for (i = 0; i < nsb; i++) {
			struct sblk *b = &sb[i];
			if (!b->alive) continue;
			if (b->term == TR_GOTO) {
				int nt = s_resolve(b->t);
				if (nt != b->t) { b->t = nt; changed = 1; }
			} else if (b->term == TR_BR) {
				int nt = s_resolve(b->t), nf = s_resolve(b->f);
				if (nt == nf) {
					/* обе ветви в одно место: условие остаётся оператором */
					Node *e;
					if (npool >= MAXNODE) { sfail = 1; return; }
					e = &pool[npool++];
					memset(e, 0, sizeof *e);
					e->op = -1;
					e->val = b->c;
					s_addstmt(i, e);
					b->term = TR_GOTO; b->t = nt; changed = 1;
				}
				else if (nt != b->t || nf != b->f) { b->t = nt; b->f = nf; changed = 1; }
			}
		}
		if (changed) continue;
		s_prune();
		s_preds();
		/* 2. короткий хвост возврата -- в переход на него */
		for (i = 0; i < nsb; i++) {
			struct sblk *b = &sb[i];
			int v;
			if (!b->alive || b->term != TR_GOTO) continue;
			v = b->t;
			if (v != i && sb[v].alive && sb[v].term == TR_RET && sb[v].ns <= 5) {
				s_append(i, v);
				b->term = TR_RET;
				b->t = -1;
				changed = 1;
			}
		}
		if (changed) continue;
		/* 3. линейные цепочки A -> B, у B один вход */
		for (i = 0; i < nsb && !changed; i++) {
			struct sblk *b = &sb[i];
			int v;
			if (!b->alive || b->term != TR_GOTO) continue;
			v = b->t;
			if (v != i && v != sentry && sb[v].alive && spred_cnt[v] == 1) {
				s_append(i, v);
				b->term = sb[v].term;
				b->c = sb[v].c; b->t = sb[v].t; b->f = sb[v].f;
				sb[v].alive = 0;
				changed = 1;
			}
		}
		if (changed) continue;
		/* 4. && / || из пустых блоков-ветвлений с одним входом */
		for (i = 0; i < nsb && !changed && !sfail; i++) {
			struct sblk *b = &sb[i];
			int t1, f1;
			if (!b->alive || b->term != TR_BR) continue;
			t1 = b->t; f1 = b->f;
			if (s_cond_pure_leafblk(f1, i)) {
				struct sblk *fb = &sb[f1];
				if (fb->t == t1) {          /* c1 || c2 */
					b->c = s_newcnd(CK_OR, NULL, b->c, fb->c);
					b->f = fb->f;
					fb->alive = 0; changed = 1;
				} else if (fb->f == t1) {   /* c1 || !c2 */
					b->c = s_newcnd(CK_OR, NULL, b->c, s_neg(fb->c));
					b->f = fb->t;
					fb->alive = 0; changed = 1;
				}
				if (changed) break;
			}
			if (s_cond_pure_leafblk(t1, i)) {
				struct sblk *tb = &sb[t1];
				if (tb->f == f1) {          /* c1 && c2 */
					b->c = s_newcnd(CK_AND, NULL, b->c, tb->c);
					b->t = tb->t;
					tb->alive = 0; changed = 1;
				} else if (tb->t == f1) {   /* c1 && !c2 */
					b->c = s_newcnd(CK_AND, NULL, b->c, s_neg(tb->c));
					b->t = tb->f;
					tb->alive = 0; changed = 1;
				}
			}
		}
	}
	s_prune();
}

/* ---------- for range ---------- */

static int s_assigns_temp(int h, int tnum);

/* предел цикла: константы и временные, не изменяемые в теле */
static int s_pure_limit(Node *n, int body)
{
	if (!n) return 0;
	if (n->op == 4) return n->name[0] == 0;
	if (n->op == 8)
		return memtemp(n) < 0 && !s_assigns_temp(body, (int)n->rval);
	if (n->op == 10 || n->op == 11 || n->op == 14 || n->op == 18 || n->op == 19)
		return !is_float(n->ty) && s_pure_limit(n->l, body) && s_pure_limit(n->r, body);
	return 0;
}

static int s_node_assigns(Node *n, int tnum)
{
	if (!n) return 0;
	if (n->op == 49 && n->l && n->l->op == 8 && n->l->rval == tnum)
		return 1;
	/* присваивание внутри выражения / incr -- консервативно: любое
	 * присваивание этой временной где угодно в дереве */
	if (is_leaf(n->op)) return 0;
	return s_node_assigns(n->l, tnum) || (n->r && s_node_assigns(n->r, tnum));
}

static int s_cond_assigns(int c, int tnum)
{
	if (cnd[c].k == CK_LEAF)
		return s_node_assigns(cnd[c].n, tnum);
	if (cnd[c].k == CK_NOT)
		return s_cond_assigns(cnd[c].a, tnum);
	return s_cond_assigns(cnd[c].a, tnum) || s_cond_assigns(cnd[c].b, tnum);
}

static int s_assigns_temp(int h, int tnum)
{
	for (; h >= 0; h = sn[h].next) {
		switch (sn[h].k) {
		case SN_STMT:
			if (s_node_assigns(sn[h].n, tnum)) return 1;
			break;
		case SN_EVAL: case SN_SETPCC:
			if (s_cond_assigns(sn[h].c, tnum)) return 1;
			break;
		case SN_IF: case SN_LOOP: case SN_FOR: case SN_PCIF:
			if (sn[h].k == SN_IF && s_cond_assigns(sn[h].c, tnum)) return 1;
			if (sn[h].k == SN_FOR && sn[h].v == tnum) return 1;
			if (s_assigns_temp(sn[h].a, tnum) || s_assigns_temp(sn[h].b, tnum))
				return 1;
			break;
		}
	}
	return 0;
}

/* continue этого цикла (не вложенных) */
static int s_has_cont(int h)
{
	for (; h >= 0; h = sn[h].next) {
		if (sn[h].k == SN_CONT) return 1;
		if (sn[h].k == SN_IF || sn[h].k == SN_PCIF)
			if (s_has_cont(sn[h].a) || s_has_cont(sn[h].b)) return 1;
	}
	return 0;
}

/* i = i + 1 той же временной, тип int/long со знаком */
static int s_is_inc1(Node *n, int tnum, int ty)
{
	Node *r;
	if (!n || n->op != 49 || !n->l || n->l->op != 8 || n->l->rval != tnum)
		return 0;
	if (memtemp(n->l) >= 0 || is_unsigned(n->l->ty) || is_float(n->l->ty) ||
	    is_pointer(n->l->ty) || n->l->ty != ty)
		return 0;
	r = n->r;
	if (!r || r->op != 10 || !r->l || !r->r) return 0;
	if (r->l->op != 8 || r->l->rval != tnum) return 0;
	if (r->r->op != 4 || r->r->name[0] || r->r->val != 1) return 0;
	return 1;
}

static int nfor;

static void s_forrange(int h)
{
	int prev = -1;
	for (; h >= 0; prev = h, h = sn[h].next) {
		int lp, first, last, beforelast, c, cmp, tnum, ty;
		Node *init, *cn, *lim;
		if (sn[h].k == SN_IF || sn[h].k == SN_LOOP || sn[h].k == SN_FOR ||
		    sn[h].k == SN_PCIF) {
			s_forrange(sn[h].a);
			s_forrange(sn[h].b);
		}
		/* i = CONST; while True: if i >= LIM: break; ...; i = i + 1 */
		if (sn[h].k != SN_STMT) continue;
		init = sn[h].n;
		lp = sn[h].next;
		if (lp < 0 || sn[lp].k != SN_LOOP) continue;
		if (!init || init->op != 49 || !init->l || init->l->op != 8 ||
		    memtemp(init->l) >= 0 || !init->r || init->r->op != 4 ||
		    init->r->name[0] || init->r->val < 0 || init->r->val > 0x7ffffff0)
			continue;
		tnum = (int)init->l->rval;
		ty = init->l->ty;
		if (is_unsigned(ty) || is_float(ty) || is_pointer(ty) || tybits(ty) < 32)
			continue;
		first = sn[lp].a;
		if (first < 0 || sn[first].k != SN_IF || sn[first].b >= 0) continue;
		if (sn[first].a < 0 || sn[sn[first].a].k != SN_BREAK ||
		    sn[sn[first].a].next >= 0)
			continue;
		c = sn[first].c;
		cmp = 0;
		if (cnd[c].k == CK_LEAF && cnd[c].n->l && cnd[c].n->l->op == 29)
			cmp = 29;               /* i >= LIM */
		else if (cnd[c].k == CK_NOT && cnd[cnd[c].a].k == CK_LEAF &&
		    cnd[cnd[c].a].n->l && cnd[cnd[c].a].n->l->op == 28)
			cmp = 28, c = cnd[c].a; /* not (i < LIM) */
		if (!cmp) continue;
		cn = cnd[c].n->l;
		if (!cn->l || cn->l->op != 8 || cn->l->rval != tnum || cn->l->ty != ty)
			continue;
		if (cn->r == NULL || cn->r->ty != ty) continue;
		lim = cn->r;
		/* последний оператор тела -- i = i + 1 */
		last = sn[first].next; beforelast = first;
		if (last < 0) continue;
		while (sn[last].next >= 0) { beforelast = last; last = sn[last].next; }
		if (sn[last].k != SN_STMT || !s_is_inc1(sn[last].n, tnum, ty))
			continue;
		/* тело: между проверкой и инкрементом */
		sn[beforelast].next = -1;
		{
			int body = sn[first].next == last ? -1 : sn[first].next;
			int okb = !s_assigns_temp(body, tnum) && !s_has_cont(body) &&
			    s_pure_limit(lim, body);
			if (!okb) {
				sn[beforelast].next = last;
				continue;
			}
			sn[h].k = SN_FOR;
			sn[h].n = lim;
			sn[h].v = tnum;
			sn[h].v2 = (int)init->r->val;
			sn[h].ty = ty;
			sn[h].a = body;
			sn[h].next = sn[lp].next;
			nfor++;
			s_forrange(body);       /* вложенные циклы тела */
		}
	}
	(void)prev;
}

/* ---------- печать ---------- */

static void s_emit_cond(int c)
{
	switch (cnd[c].k) {
	case CK_LEAF: {
		Node *n = cnd[c].n;
		if (n->l && is_unsigned(n->l->ty)) {
			u_open();
			emit_expr(n->l, n->l->ty);
			u_close(tybits(n->l->ty));
		} else
			emit_expr(n->l, n->l ? n->l->ty : 6);
		break;
	}
	case CK_NOT:
		printf("not (");
		s_emit_cond(cnd[c].a);
		printf(")");
		break;
	case CK_AND: case CK_OR:
		printf("(");
		s_emit_cond(cnd[c].a);
		printf(cnd[c].k == CK_AND ? ") and (" : ") or (");
		s_emit_cond(cnd[c].b);
		printf(")");
		break;
	}
}

static void s_print(int h)
{
	int any = 0;
	tbw_reset();
	for (; h >= 0; h = sn[h].next) {
		struct snode *x = &sn[h];
		any = 1;
		if (x->k != SN_STMT)
			tbw_reset();
		switch (x->k) {
		case SN_STMT:
			emit_stmt(x->n);
			break;
		case SN_RET:
			if (s_hasframe) { pads(ind); printf("SP = fb - %d\n", s_frame); }
			pads(ind); printf("return a0\n");
			break;
		case SN_EVAL:
			pads(ind); printf("if ");
			s_emit_cond(x->c);
			printf(": pass\n");
			break;
		case SN_BREAK:
			pads(ind); printf("break\n");
			break;
		case SN_CONT:
			pads(ind); printf("continue\n");
			break;
		case SN_SETPC:
			pads(ind); printf("pc = %d\n", x->v);
			break;
		case SN_SETPCC:
			pads(ind); printf("pc = %d if ", x->v);
			s_emit_cond(x->c);
			printf(" else %d\n", x->v2);
			break;
		case SN_PCIF:
			pads(ind); printf("if pc == %d:\n", x->v);
			ind += 4; s_print(x->a); ind -= 4;
			break;
		case SN_IF:
			pads(ind); printf("if ");
			s_emit_cond(x->c);
			printf(":\n");
			ind += 4; s_print(x->a); ind -= 4;
			/* else: if ... -> elif (цепочки switch) */
			while (x->b >= 0 && sn[x->b].k == SN_IF && sn[x->b].next < 0) {
				x = &sn[x->b];
				pads(ind); printf("elif ");
				s_emit_cond(x->c);
				printf(":\n");
				ind += 4; s_print(x->a); ind -= 4;
			}
			if (x->b >= 0) {
				pads(ind); printf("else:\n");
				ind += 4; s_print(x->b); ind -= 4;
			}
			break;
		case SN_LOOP:
			pads(ind); printf("while True:\n");
			ind += 4; s_print(x->a); ind -= 4;
			break;
		case SN_FOR:
			pads(ind); printf("for t%d in range(", x->v);
			if (x->v2) printf("%d, ", x->v2);
			emit_expr(x->n, x->ty);
			printf("):\n");
			ind += 4; s_print(x->a); ind -= 4;
			/* как в C: после полного прохода i == max(начало, предел) */
			pads(ind); printf("else:\n");
			pads(ind + 4); printf("t%d = max(%d, ", x->v, x->v2);
			emit_expr(x->n, x->ty);
			printf(")\n");
			break;
		}
	}
	if (!any) { pads(ind); printf("pass\n"); }
}

/* убрать continue в конце тела цикла (верхний уровень) */
static void s_cleanup(int h)
{
	for (; h >= 0; h = sn[h].next) {
		if (sn[h].k == SN_LOOP || sn[h].k == SN_FOR) {
			int p = -1, q = sn[h].a;
			s_cleanup(sn[h].a);
			while (q >= 0 && sn[q].next >= 0) { p = q; q = sn[q].next; }
			if (q >= 0 && sn[q].k == SN_CONT && sn[h].k == SN_LOOP) {
				if (p < 0) sn[h].a = -1; else sn[p].next = -1;
			}
		} else if (sn[h].k == SN_IF || sn[h].k == SN_PCIF) {
			s_cleanup(sn[h].a);
			s_cleanup(sn[h].b);
		}
	}
}

static int s_count_pc(int h)
{
	int n = 0;
	for (; h >= 0; h = sn[h].next) {
		if (sn[h].k == SN_PCIF || sn[h].k == SN_SETPC || sn[h].k == SN_SETPCC) n++;
		n += s_count_pc(sn[h].a) + s_count_pc(sn[h].b);
	}
	return n;
}

int s_stat_fns, s_stat_struct, s_stat_partial;

/*
 * Вывести тело функции структурно. 0 -- отказ (ничего не напечатано),
 * тогда вызывающий выводит прежний диспетчер.
 */
static int emit_structured(int retlbl, int hasframe, int frame)
{
	struct slist body;
	struct sctx cx;
	sword *all, *stop;
	int i, ok = 0;
	int cap = nitems * 2 + 64;

	s_stat_fns++;
	sfail = 0;
	nsb = nspool = ncnd = nsn = 0;
	sbcap = cap; spoolcap = cap * 8; cndcap = cap * 4; sncap = cap * 16;
	sb = malloc(sbcap * sizeof *sb);
	spool = malloc(spoolcap * sizeof *spool);
	cnd = malloc(cndcap * sizeof *cnd);
	sn = malloc(sncap * sizeof *sn);
	sstk = malloc((cap + 16) * sizeof(int));
	spred_cnt = malloc((cap + 16) * sizeof(int));
	lmap_key = lmap_val = NULL;
	sarena = NULL;
	if (!sb || !spool || !cnd || !sn || !sstk || !spred_cnt)
		goto out;
	if (!s_build(retlbl))
		goto out;
	s_simplify();
	if (sfail) goto out;
	snw = (nsb + 1 + 63) / 64;
	all = set_new();
	stop = set_new();
	if (sfail) goto out;
	for (i = 0; i < nsb; i++)
		if (sb[i].alive) SADD(all, i);
	cx.stop = stop; cx.cont = -1; cx.brk = -1; cx.disp = 0; cx.flag = NULL;
	sl_init(&body);
	s_region(sentry, all, &cx, &body);
	if (sfail) goto out;
	s_cleanup(body.h);
	s_forrange(body.h);
	if (sfail) goto out;
	s_hasframe = hasframe;
	s_frame = frame;
	if (s_count_pc(body.h)) s_stat_partial++; else s_stat_struct++;
	ind = 4;
	s_print(body.h);
	ind = 12;
	ok = 1;
out:
	sarena_free();
	free(sb); free(spool); free(cnd); free(sn); free(sstk); free(spred_cnt);
	free(lmap_key); free(lmap_val);
	sb = NULL; spool = NULL; cnd = NULL; sn = NULL; sstk = NULL; spred_cnt = NULL;
	lmap_key = lmap_val = NULL;
	return ok;
}
