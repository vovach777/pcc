#include <stdio.h>
#include <stdlib.h>
typedef int (*binop)(int, int);
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
static binop table[] = { add, sub, &mul };
struct op { const char *name; binop f; };
static struct op ops[] = { { "add", add }, { "sub", sub }, { "mul", mul } };
static int apply(binop f, int a, int b) { return f(a, b); }
static binop pick(int i) { return i < 3 ? table[i] : NULL; }
static int cmp_int(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
int main(void)
{
	int i, s = 0;
	binop f = NULL;
	for (i = 0; i < 3; i++) {
		s += table[i](10, 3);
		s += apply(ops[i].f, 7, 2);
		printf("%s(5,4)=%d ", ops[i].name, (*ops[i].f)(5, 4));
	}
	if (f == NULL && pick(5) == NULL && pick(0) == add && pick(1) != add)
		s += 1000;
	printf("\ns=%d\n", s);
	(void)cmp_int;
	return s & 255;
}
