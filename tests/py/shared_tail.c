/* общий хвост ветвей с одним входом: "if pc == e: хвост" вместо диспетчера */
#include <stdio.h>
static int tr;
static void st(int k) { tr = tr * 31 + k; }
static int f(int a, int b) {
	int i, s = 0;
	if (a > 2) {
		if (b & 1) { st(1); goto tail; }
		st(2);
		if (b > 5) goto tail;
		st(3);
	} else {
		for (i = 0; i < a + 3; i++) {
			if (i == b) goto tail;      /* выход из цикла прямо в хвост */
			s += i;
		}
		st(4);
		if (s > 3) goto out;
	}
	st(5);
	goto out;
tail:                                   /* большой хвост с циклом */
	for (i = 0; i < 3; i++) {
		st(10 + i);
		if (i == b - 7) break;
		s += i * b;
	}
	if (s & 1) st(20); else st(21);
	st(22);
out:
	return s + tr % 1000;
}
static int g(int x) {                   /* вложенные хвосты */
	int r = 0;
	while (x > 0) {
		if (x % 3 == 0) { r += 1; goto t1; }
		if (x % 5 == 0) { r += 2; if (x > 20) goto t2; goto t1; }
		r += 3;
		x--;
		continue;
	t1:
		r *= 2; r ^= x; st(r & 7); st(x); if (r > 100) goto t2;
		x -= 2;
		continue;
	t2:
		r -= 7; st(r); st(x); st(r ^ x); x -= 4;
	}
	return r;
}
int main(void) {
	int a, b, s = 0;
	for (a = 0; a < 6; a++)
		for (b = 0; b < 10; b++) { tr = 0; s = s * 7 + f(a, b); }
	for (a = 0; a < 40; a++) s += g(a);
	printf("%d %d\n", s, tr);
	return 0;
}
