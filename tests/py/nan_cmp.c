/* Сравнения с NaN: фронтенд обращает условие для ветки "иначе"
 * (LT -> GE, ATTR_FP_SWAPPED); для float/double это неверно на NaN. */
#include <stdio.h>
static int ifs(double x, double y) {
    int r = 0;
    if (x < y) r |= 1;
    if (x <= y) r |= 2;
    if (x > y) r |= 4;
    if (x >= y) r |= 8;
    if (x == y) r |= 16;
    if (x != y) r |= 32;
    if (!(x < y)) r |= 64;
    if (!(x >= y)) r |= 128;
    return r;
}
static int logic(double x, double y) {
    int r = 0, k = 0;
    if (x < y && y < 10.0) r |= 1;
    if (x > y || y > 10.0) r |= 2;
    if (!(x <= y) || x != x) r |= 4;
    r |= (x < y ? 8 : 16);
    while (x >= y) { r |= 32; break; }
    do { k++; } while (x > y && k < 3);
    return r + 64 * k;
}
static int fl(float x, float y) { return (x < y) + 2 * (x >= y) + 4 * !(x > y); }
int main(void) {
    volatile double z = 0.0;
    double n = z / z, v[3];
    int i, j;
    v[0] = 1.0; v[1] = n; v[2] = -2.5;
    for (i = 0; i < 3; i++)
        for (j = 0; j < 3; j++)
            printf("%d %d: %d %d %d\n", i, j, ifs(v[i], v[j]), logic(v[i], v[j]),
                   fl((float)v[i], (float)v[j]));
    return 0;
}
