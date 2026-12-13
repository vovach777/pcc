/* скалярная статика без взятого адреса -- глобалы Питона (cc2 -noglobals -- нет) */
#include <stdio.h>
#include <string.h>
int gi = 5, gz;
static unsigned gu = 0xfffffff0u;
signed char gc = 120;
unsigned char guc = 250;
short gs = -32768;
long long gll = 0x7fffffffffffffffLL;  /* 64-битный инициализатор */
unsigned long long gull;
double gd = 1.5;
float gf = 2.25f;               /* float: остаётся в памяти (округление f32) */
char *gp = "abc";
int aliased = 7;                /* адрес взят в данных */
int *pa = &aliased;
int taken = 3;                  /* адрес взят в коде */
struct S { int a, b; } gsx;     /* поле 0 через NAME, структура -- через адрес */
union U { int i; unsigned char c[4]; } gun;
static int bump(void) { static int cnt; return ++cnt; }
static void touch(int *p) { *p += 10; }
static int side(void) { gi += 100; return gi; }
int main(void) {
	int i, x;
	for (i = 0; i < 20; i++) { gc++; guc += 3; gs--; gu += 5; }
	gll--; gull--;
	gd = gd * 3; gf = gf / 3;
	x = gz = gi = 9;
	printf("%d %d %d %u %d %d %u\n", gc, guc, gs, gu, x, gz, gi);
	printf("%lld %llu %g %.9g %c\n", gll, gull, gd, gf, gp[1]);
	*pa = 8; touch(&taken);
	printf("%d %d\n", aliased, taken);
	gsx.a = 4; memset(&gsx, 0, sizeof gsx); gsx.b = 2;
	printf("%d %d\n", gsx.a, gsx.b);
	gun.i = 0x01020304;
	printf("%d %d\n", gun.c[0], gun.i);
	for (i = 0; i < 5; i++) bump();
	printf("%d\n", bump());
	gi = 1; x = side(); x += gi;
	printf("%d %d\n", x, gi);
	return gc + gi;
}
