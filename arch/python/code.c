/*	$Id$	*/
/*
 * Copyright (c) 2003 Anders Magnusson (ragge@ludd.luth.se).
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 * 3. The name of the author may not be used to endorse or promote products
 *    derived from this software without specific prior written permission
 *
 * THIS SOFTWARE IS PROVIDED BY THE AUTHOR ``AS IS'' AND ANY EXPRESS OR
 * IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
 * OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
 * IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY DIRECT, INDIRECT,
 * INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT
 * NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
 * THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */


# include "pass1.h"

#ifndef LANG_CXX
#define NODE P1ND
#undef NIL
#define NIL NULL
#define	talloc p1alloc
#define	sap sss
#define	n_type ptype
#undef	n_ap
#define	n_ap pss
#undef	n_df
#define	n_df pdf
#endif

/*
 * Print out assembler segment name.
 */
void
setseg(int seg, char *name)
{
	/* python target: no assembler segments */
	(void)seg; (void)name;
}

void
defalign(int al)
{
	(void)al; /* python target */
}

/*
 * Define everything needed to print out some data (or text).
 * This means segment, alignment, visibility, etc.
 */
void
defloc(struct symtab *sp)
{
	static char *loctbl[] = { "text", "data", "data" };
	TWORD t;
	char *n;
	int s;

	t = sp->stype;
	s = ISFTN(t) ? PROG : ISCON(cqual(t, sp->squal)) ? RDATA : DATA;
	if (s != lastloc)
		printf("	.%s\n", loctbl[s]);
	lastloc = s;
	n = getexname(sp);
	if (sp->sclass == EXTDEF)
		printf("	.globl %s\n", n);
	if (sp->slevel == 0) {
		printf("%s:\n", n);
		printf("~~%s:\n", n+1);
	} else {
		printf(LABFMT ":\n", sp->soffset);
	}
}

/*
 * Code for the end of a function. Deals with struct return here.
 * On pdp11 we use a static bounce-buffer for struct return, 
 * which address is returned in r0.
 */
void
efcode(void)
{
	struct symtab *sp;
	NODE *p, *q;

	if (cftnsp->stype != STRTY+FTN && cftnsp->stype != UNIONTY+FTN)
		return;

	/* Handcraft a static buffer */
	sp = getsymtab("007", SSTMT);
	sp->stype = DECREF(cftnsp->stype);
	sp->sdf = cftnsp->sdf;
	sp->sap = cftnsp->sap;
	sp->sclass = STATIC;
	sp->soffset = getlab();
	sp->slevel = 1;
	defzero(sp);

	/* create struct assignment */
	q = nametree(sp);
	p = block(REG, NIL, NIL, PTR+STRTY, 0, cftnsp->sap);
	p = buildtree(UMUL, p, NIL);
	p = buildtree(ASSIGN, q, p);
	ecomp(p);

	/* return address of buffer */
	q = buildtree(ADDROF, nametree(sp), NIL);
	p = block(REG, NIL, NIL, PTR+STRTY, 0, cftnsp->sap);
	p = buildtree(ASSIGN, p, q);
	ecomp(p);
}

static int py_va_off = -1;

/*
 * code for the beginning of a function; a is an array of
 * indices in symtab for the arguments; n is the number
 */
void
bfcode(struct symtab **sp, int cnt)
{
	struct symtab *sp2;
	NODE *n;
	int i;

	/* вариадическая функция: смещение первого безымянного аргумента в
	 * кадре (байты от fb) -- для cc2 и для va_start */
	py_va_off = -1;
	if (cftnsp->sdf != NULL && cftnsp->sdf->dlst != NULL &&
	    pr_hasell(cftnsp->sdf->dlst)) {
		char buf[300];
		int end = ARGINIT / SZCHAR;
		for (i = 0; i < cnt; i++) {
			int e = (int)(sp[i]->soffset / SZCHAR) +
			    (((int)(tsize(sp[i]->stype, sp[i]->sdf, sp[i]->sap) /
			    SZCHAR) + 7) & ~7);
			if (e > end)
				end = e;
		}
		py_va_off = end;
		snprintf(buf, sizeof buf, "@vararg %s %d", getexname(cftnsp), end);
		send_passt(IP_ASM, xstrdup(buf));
	}

	/* структуры по значению: cc2.python не видит их раскладку из
	 * обращений в теле (поля читаются как отдельные слоты), поэтому
	 * сообщаем её строкой "$ @starg <функция> <смещение> <размер>" */
	for (i = 0; i < cnt; i++) {
		char buf[300];
		if (sp[i]->stype != STRTY && sp[i]->stype != UNIONTY)
			continue;
		snprintf(buf, sizeof buf, "@starg %s %d %d",
		    getexname(cftnsp), (int)(sp[i]->soffset / SZCHAR),
		    (int)(tsize(sp[i]->stype, sp[i]->sdf, sp[i]->sap) / SZCHAR));
		send_passt(IP_ASM, xstrdup(buf));
	}

	if (xtemps == 0)
		return;

	/* put arguments in temporaries */
	for (i = 0; i < cnt; i++) {
		if (sp[i]->stype == STRTY || sp[i]->stype == UNIONTY ||
		    cisreg(sp[i]->stype) == 0)
			continue;
		sp2 = sp[i];
		n = tempnode(0, sp[i]->stype, sp[i]->sdf, sp[i]->sap);
		n = buildtree(ASSIGN, n, nametree(sp2));
		sp[i]->soffset = regno(n->n_left);
		sp[i]->sflags |= STNODE;
		ecomp(n);
	}
}


/* va_start(ap, last): ap = fb + py_va_off */
P1ND *
python_va_start(P1ND *a)
{
	P1ND *p, *q;

	if (py_va_off < 0) {
		uerror("va_start in a function without ...");
		return a;
	}
	p = block(REG, NULL, NULL, PTR|CHAR, 0, 0);
	regno(p) = FPREG;
	p = buildtree(PLUS, p, bcon(py_va_off));
	q = block(NAME, NULL, NULL, PTR+VOID, 0, 0);
	q = buildtree(CAST, q, p);
	p = q->n_right;
	p1nfree(q->n_left);
	p1nfree(q);
	p = buildtree(ASSIGN, a->n_left, p);
	p1tfree(a->n_right);
	p1nfree(a);
	return p;
}

/* called just before final exit */
/* flag is 1 if errors, 0 if none */
void
ejobcode(int flag)
{
}

void
bjobcode(void)
{
	extern char *asspace;
	/* python: скалярные локалы и параметры -- во временных (TEMP),
	 * cc2.python делает из них переменные Python; со взятым адресом
	 * они приходят как ADDROF(TEMP) и получают слот в кадре. */
	xtemps = 1;
	/* ".word" is not printed out for pdp11 as */
	astypnames[INT] = astypnames[UNSIGNED] = "";
	asspace = ".=.+"; /* advance counter, not .space */
}

/*
 * Called with a function call with arguments as argument.
 * This is done early in buildtree() and only done once.
 * Returns p.
 */
NODE *
funcode(NODE *p)
{
	NODE *r, *l;

	/* Fix function call arguments. On x86, just add funarg */
	for (r = p->n_right; r->n_op == CM; r = r->n_left) {
		if (r->n_right->n_op != STARG)
			r->n_right = block(FUNARG, r->n_right, NIL,
			    r->n_right->n_type, r->n_right->n_df,
			    r->n_right->n_ap);
	}
	if (r->n_op != STARG) {
		l = talloc();
		*l = *r;
		r->n_op = FUNARG;
		r->n_left = l;
		r->n_type = l->n_type;
	}
	return p;
}

/* fix up type of field p */
void
fldty(struct symtab *p)
{
}

/*
 * XXX - fix genswitch.
 */
int
mygenswitch(int num, TWORD type, struct swents **p, int n)
{
	return 0;
}

/*
 * Return "canonical frame address".
 */
NODE *
builtin_cfa(const struct bitable *bt, NODE *a)
{
	uerror(__func__);
	return bcon(0);
}

NODE *
builtin_return_address(const struct bitable *bt, NODE *a)
{
	uerror(__func__);
	return bcon(0);
}

NODE *
builtin_frame_address(const struct bitable *bt, NODE *a)
{
	uerror(__func__);
	return bcon(0);
}
