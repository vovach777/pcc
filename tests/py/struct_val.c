#include <stdio.h>
#include <string.h>
/* структуры по значению: присваивание (STASG), аргументы (STARG), возврат (STCALL) */
struct C3 { char a, b, c; };
struct In { short x; struct C3 c; };
struct Out { int k; struct In in; double z; };
union U { int i; float f; char b[6]; };
struct V { int v[3]; };
static struct V mkv(int a) { struct V r; r.v[0] = a; r.v[1] = a + 1; r.v[2] = a + 2; return r; }
static int two(struct V a, struct V b) { return a.v[0] * 100 + b.v[0]; }
static int mix(char c, struct C3 s, int i, struct Out o, double d, struct C3 t) {
	return c + s.a + s.b + s.c + i + o.k + o.in.x + o.in.c.c + (int)o.z + (int)d + t.a * 1000 + t.c;
}
static int modp(struct V a) { int *p = &a.v[1]; *p = 50; a.v[2]++; return a.v[0] + a.v[1] + a.v[2]; }
static int unused(int x, struct V a, int y) { return x - y; }
static inline int inl(struct C3 s) { return s.a * s.b - s.c; }
static int uarg(union U u) { return u.b[0] + u.b[5]; }
static int rec(struct V a, int n) { if (n == 0) return a.v[0] + a.v[1] + a.v[2]; a.v[n % 3] += n; return rec(a, n - 1) + a.v[0]; }
typedef int (*fp)(struct V, struct V);
struct Out gout;
int main(void) {
	struct C3 s = {1, 2, 3}, t = {4, 5, 6};
	struct Out o, o2; struct V v = mkv(7), arr[3]; union U u, u2; fp f = two; int i;
	o.k = 10; o.in.x = 20; o.in.c = s; o.z = 2.5;
	o2 = o; o2.in.c.c = 99;
	printf("%d %d %d\n", o.in.c.c, o2.in.c.c, o2.in.c.a);
	printf("%d\n", mix(5, s, 6, o, 7.9, t));
	printf("%d\n", two(mkv(1), mkv(2)));
	printf("%d %d\n", modp(v), v.v[1] + v.v[2]);
	printf("%d %d\n", unused(9, v, 4), inl(t));
	memset(&u, 0, sizeof u); u.b[0] = 11; u.b[5] = 22; u2 = u;
	printf("%d %d\n", uarg(u2), (int)sizeof u);
	for (i = 0; i < 3; i++) arr[i] = mkv(i * 10);
	arr[0] = arr[2];
	printf("%d %d %d\n", arr[0].v[2], arr[1].v[0], f(arr[1], arr[2]));
	printf("%d\n", rec(v, 5));
	gout = o; gout.in = o2.in;
	printf("%d %d\n", gout.in.c.c, gout.k);
	{ struct V *pv = &arr[1]; *pv = *(pv + 1); printf("%d\n", arr[1].v[1]); }
	{ struct C3 x = (i > 1 ? s : t); printf("%d\n", x.a); }
	return 0;
}
