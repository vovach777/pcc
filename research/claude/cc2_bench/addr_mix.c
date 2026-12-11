int printf(char *f, ...);
void inc(int *p) { *p = *p + 1; }
void incll(long long *p) { *p = *p * 3 + 1; }
int sum(int n, int *acc) { int i; for (i = 0; i < n; i++) *acc += i; return *acc; }
int byref(int a, int b) { inc(&a); inc(&b); inc(&a); return a * 10 + b; }
int rec(int d) { int x = d; int arr[3]; arr[0] = d; if (d > 0) { rec(d - 1); } inc(&x); return x - d + arr[0]; }
unsigned hash(char *s) { unsigned h = 2166136261u; while (*s) { h ^= (unsigned char)*s++; h *= 16777619u; } return h; }
int unused(int u, int v) { return v; }
char cfun(char c) { return c + 1; }
int main(void) {
	int s = 0, k = 5;
	long long q = 7;
	unsigned char uc = 250;
	short sh = 32000;
	incll(&q); incll(&q);
	inc(&k);
	uc += 10; sh += 1000;
	printf("%d %d %d %d %d %d %d %d\n", sum(10, &s), byref(1, 2), rec(5), (int)q, k, uc, sh, unused(9, 4));
	printf("%u %d\n", hash("hello"), cfun(127));
	return 0;
}
