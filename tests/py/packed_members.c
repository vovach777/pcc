/* Невыровненные члены упакованных структур: чтение, запись, составное
 * присваивание, ++, массивы упакованных структур, #pragma pack. */
#include <stdio.h>

struct __attribute__((packed)) P {
	char c;
	int i;
	short s;
	unsigned u;
	long long q;
	unsigned long long uq;
	signed char sc;
};

#pragma pack(push, 2)
struct Q { char c; int i; long long q; };
#pragma pack(pop)

struct __attribute__((packed)) R { char c; struct { char a; int b; } in; short t; };

static struct P arr[3];

static unsigned long long h(unsigned long long x, unsigned long long v)
{
	return (x ^ v) * 1099511628211ULL;
}

int main(void)
{
	struct P *p;
	struct Q q[3];
	struct R r;
	unsigned long long acc = 1469598103934665603ULL;
	int k;

	for (k = 0; k < 3; k++) {
		p = &arr[k];
		p->c = (char)k;
		p->i = -123456789 + k;
		p->s = (short)(-1234 - k);
		p->u = 0xdeadbeefu + k;
		p->q = -0x123456789abcLL * (k + 1);
		p->uq = 0xfedcba9876543210ULL + k;
		p->sc = (signed char)(-5 - k);
	}
	for (k = 0; k < 3; k++) {
		p = &arr[k];
		p->i += 7;
		p->s *= 3;
		p->u ^= 0x0f0f0f0fu;
		p->q -= 11;
		p->uq >>= 3;
		p->i++;
		++p->u;
		acc = h(acc, (unsigned long long)p->i);
		acc = h(acc, (unsigned long long)p->s);
		acc = h(acc, p->u);
		acc = h(acc, (unsigned long long)p->q);
		acc = h(acc, p->uq);
		acc = h(acc, (unsigned long long)p->sc);
		printf("%d %d %u %lld %llu %d\n", p->i, p->s, p->u, p->q, p->uq, p->sc);
	}
	for (k = 0; k < 3; k++) {
		q[k].c = 'a' + k;
		q[k].i = 1000000 * (k + 1) + 7;
		q[k].q = -(1LL << 40) + k;
	}
	for (k = 0; k < 3; k++) {
		q[k].i -= q[k].c;
		acc = h(acc, (unsigned long long)q[k].i);
		acc = h(acc, (unsigned long long)q[k].q);
		printf("Q %d %lld\n", q[k].i, q[k].q);
	}
	r.c = 1; r.in.a = 2; r.in.b = 0x11223344; r.t = -2;
	r.in.b += r.t;
	acc = h(acc, (unsigned long long)r.in.b);
	printf("R %d %d sizes %d %d %d\n", r.in.b, r.t,
	    (int)sizeof(struct P), (int)sizeof(struct Q), (int)sizeof(struct R));
	printf("acc %llu\n", acc);
	return 0;
}
