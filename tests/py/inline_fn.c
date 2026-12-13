/* static inline: pcc выводит тело позже, перенумеровав метки (inline.c,
 * puto); метка возврата в эпилоге должна сдвигаться вместе с ними. */
#include <stdio.h>
static int tab[8] = { 3, 1, 4, 1, 5, 9, 2, 6 };
static inline int pick(int i) { if (i < 0) return -1; return i < 8 ? tab[i] : 0; }
static inline int clampi(int v, int lo, int hi) { return v < lo ? lo : v > hi ? hi : v; }
static inline int sum_to(int n) { int s = 0, i; for (i = 0; i < n; i++) { if (i == 5) return s * 100; s += pick(i); } return s; }
int main(void) {
    int i;
    for (i = -2; i < 10; i++)
        printf("%d %d %d %d\n", i, pick(i), clampi(i * 3, 0, 20), sum_to(i));
    return 0;
}
