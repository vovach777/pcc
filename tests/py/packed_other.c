/* Невыровненные члены упакованных структур: указатели, float, double;
 * чтение, запись, ++ указателя, разыменование, &член, sizeof. */
#include <stdio.h>

struct node { int v; struct node *next; };

struct __attribute__((packed)) P {
	char c;
	struct node *n;
	float f;
	char d;
	double x;
	int *ip;
};

static struct P arr[3];
static struct node nodes[3];
static int ints[8];

int main(void)
{
	struct P *p;
	int k;
	double s = 0;

	for (k = 0; k < 3; k++) {
		nodes[k].v = 10 * k + 1;
		nodes[k].next = k < 2 ? &nodes[k + 1] : 0;
		ints[k] = 100 + k;
	}
	for (k = 0; k < 3; k++) {
		p = &arr[k];
		p->c = (char)k;
		p->n = &nodes[k];
		p->f = 1.25f * (k + 1);
		p->d = 'x';
		p->x = -3.5 / (k + 1);
		p->ip = &ints[k];
	}
	for (k = 0; k < 3; k++) {
		p = &arr[k];
		p->f *= 2.0f;
		p->x += p->f;
		p->ip++;
		*p->ip += 5;
		s += p->x + p->f + p->n->v + (p->n->next ? p->n->next->v : -1) + *p->ip;
		printf("%d %g %g %d %d\n", p->n->v, p->f, p->x, *p->ip,
		    (int)(p->ip - ints));
	}
	{
		double *dp = &arr[1].x;
		unsigned char *b = (unsigned char *)dp;
		printf("off %d sz %d %d b0 %d\n", (int)((char *)dp - (char *)&arr[1]),
		    (int)sizeof(arr[1].x), (int)sizeof(struct P), b[7]);
	}
	printf("s %g\n", s);
	return 0;
}
