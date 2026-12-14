/* указатель на структуру в памяти (не продвинутый в переменную Python):
 * беззнаковое сравнение не должно маскировать его шириной 0;
 * статический инициализатор "144+_st" -- имя после смещения */
#include <stdio.h>
typedef struct S { long a[6]; } S;
S st[10];
S *vtop = st + 3;
int *ip = (int *)st + 5;
S **pv = &vtop;
int cnt(void) { S *p; int n = 0; for (p = st; p <= vtop; p++) n++; return n; }
int main(void)
{
	printf("%d %d %d\n", cnt(), (int)(vtop - st), (int)(ip - (int *)st));
	return 0;
}
