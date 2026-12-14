/* Упакованные битовые поля, пересекающие байты, в невыровненном контейнере:
 * все ширины, смещения, знаковые и беззнаковые, 64-битное поле на 9 байтах,
 * запись, составные операции, ++, значение присваивания. */
#include <stdio.h>

struct __attribute__((packed)) B {
	char c;
	int a : 12;
	unsigned b : 17;
	int d : 3;
	long long q : 61;
	unsigned long long r : 64;
	int s : 1;
	unsigned long long u : 37;
	short h : 9;
};

static struct B arr[4];

#pragma pack(push, 2)
struct P2 { char c, d, e; int a : 20; long long q : 50; unsigned u : 5; };
#pragma pack(pop)
static struct P2 p2[2];

static unsigned long long mix(unsigned long long x, unsigned long long v)
{
	return (x ^ v) * 1099511628211ULL;
}

int main(void)
{
	struct B *p;
	unsigned long long acc = 1469598103934665603ULL;
	int k, v;

	for (k = 0; k < 4; k++) {
		p = &arr[k];
		p->c = (char)(k + 1);
		p->a = -1000 + 37 * k;
		p->b = 0x1abcd + k;
		p->d = -3 + k;
		p->q = -0x0123456789abcdLL * (k + 1);
		p->r = 0xfedcba9876543210ULL ^ (unsigned long long)k;
		p->s = -(k & 1);
		p->u = 0x1234567890ULL + k;
		p->h = -200 + k;
	}
	for (k = 0; k < 4; k++) {
		p = &arr[k];
		p->a += 5;
		p->b ^= 0x15555;
		p->d++;
		p->q -= 7;
		p->r >>= 1;
		p->u *= 3;
		p->h--;
		v = (p->a = p->a * 3);
		acc = mix(acc, (unsigned long long)v);
		acc = mix(acc, (unsigned long long)p->a);
		acc = mix(acc, p->b);
		acc = mix(acc, (unsigned long long)p->d);
		acc = mix(acc, (unsigned long long)p->q);
		acc = mix(acc, p->r);
		acc = mix(acc, (unsigned long long)p->s);
		acc = mix(acc, p->u);
		acc = mix(acc, (unsigned long long)p->h);
		printf("%d %u %d %lld %llu %d %llu %d c=%d\n", p->a, p->b, p->d,
		    p->q, p->r, p->s, p->u, p->h, p->c);
	}
	for (k = 0; k < 2; k++) {
		p2[k].c = 1; p2[k].d = 2; p2[k].e = 3;
		p2[k].a = -12345 - k;
		p2[k].q = 0x123456789abcLL + k;
		p2[k].u = 17 + k;
		p2[k].a -= 3;
		printf("P2 %d %lld %u\n", p2[k].a, p2[k].q, p2[k].u);
	}
	{
		/* layout: the bytes as gcc lays them out */
		unsigned char *b = (unsigned char *)&arr[1];
		for (k = 0; k < (int)sizeof(struct B); k++)
			printf("%02x", b[k]);
		printf("\n");
		b = (unsigned char *)&p2[1];
		for (k = 0; k < (int)sizeof(struct P2); k++)
			printf("%02x", b[k]);
		printf("\n");
	}
	printf("size %d %d acc %llu\n", (int)sizeof(struct B),
	    (int)sizeof(struct P2), acc);
	return 0;
}
