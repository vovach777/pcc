/* Края структуризации графа переходов: goto, switch с провалом, Duff,
 * &&/|| с побочными эффектами, break/continue во вложенных циклах,
 * счётчик for после цикла, ранний return из глубины, NaN в условиях. */
#include <stdio.h>
static unsigned tr;
static int step(int x) { tr = tr * 31u + (unsigned)x; return x; }
static int multi_break(int n) {
    int i, j = 0, s = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < n; j++) {
            if (i * j == 12) goto done;
            if (j > i) break;
            if ((i + j) % 3 == 0) continue;
            s += step(i - j);
        }
        if (s > 40) goto done;
    }
done:
    return s * 100 + i * 10 + j;
}
static int sw_fall(int x) {
    int r = 0;
    switch (x) {
    case 1: r += 1;             /* fallthrough */
    case 2: r += 2; break;
    default: r += 100;          /* default в середине */
    case 5: r += 5;
    case 6: r += 6; break;
    case 7: return -7;
    }
    return r;
}
static int duff(int n) {
    int s = 0, k = (n + 3) / 4;
    if (n <= 0) return 0;
    switch (n % 4) {
    case 0: do { s += step(1);
    case 3:      s += step(2);
    case 2:      s += step(3);
    case 1:      s += step(4);
            } while (--k > 0);
    }
    return s;
}
static int sc(int a, int b) {
    int r = 0;
    if (step(a) > 2 && step(b) < 5) r |= 1;
    if (step(a) == 0 || step(b) == 0) r |= 2;
    if ((a > 1 && b > 1) || (a < -1 && step(b) < -1)) r |= 4;
    if (!(a > 0) && !(step(b) > 0)) r |= 8;
    return r;
}
static int for_after(int n) {
    int i, j, s = 0;     /* j после цикла: при n <= 3 -- 3 */
    for (i = 0; i < n; i++) s += step(i);
    for (j = 3; j < n; j++) if (j == 7) break;
    return s * 1000 + i * 10 + j;
}
static int deep_ret(int n) {
    int i, j, k;
    for (i = 0; i < n; i++)
        for (j = 0; j < n; j++)
            for (k = 0; k < n; k++)
                if (i + j + k == 7 && step(i * j * k) > 3) return i * 100 + j * 10 + k;
    return -1;
}
static int gloop(int n) {
    int s = 0;
again:
    s += step(n);
    if (--n > 0) goto again;
    return s;
}
static int irred(int n) {
    int s = 0;
    if (n & 1) goto inside;
    while (n > 0) {
        s += step(n);
inside:
        s += 2;
        n -= 3;
    }
    return s;
}
static int nanloop(double x) {
    int k = 0;
    while (!(x < 1.0) && k < 5) { k++; x = x / 2.0; }
    do { k += 10; } while (x > 100.0 && k < 50);
    return k;
}
static int dowhile(int n) {
    int s = 0;
    do {
        if (n == 3) { n--; continue; }
        s += step(n);
    } while (--n > 0);
    return s;
}
int main(void) {
    volatile double z = 0.0;
    int i;
    for (i = 0; i < 9; i++)
        printf("%d: %d %d %d %d %d %d %d %d %d %d\n", i, multi_break(i), sw_fall(i),
               duff(i), sc(i - 4, 3 - i), for_after(i), deep_ret(i), gloop(i + 1),
               irred(i), dowhile(i), nanloop(i == 4 ? z / z : (double)(i * 40)));
    printf("tr=%u\n", tr);
    return 0;
}
