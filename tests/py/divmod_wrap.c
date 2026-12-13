/* Знаковое деление и остаток (к нулю), инлайн без tdiv/tmod: константа
 * (степень двойки и нет, отрицательная), переменная со всеми знаками;
 * заворот при приведениях (char/short/unsigned, float -> целое). */
#include <stdio.h>
static int vals[] = { -1000003, -77, -16, -15, -8, -7, -1, 0, 1, 7, 8, 15, 16, 77, 1000003 };
#define NV (int)(sizeof vals / sizeof vals[0])
int main(void) {
    int i, j;
    long acc = 0;
    for (i = 0; i < NV; i++) {
        int a = vals[i];
        long la = (long)a * 1000003L;
        printf("%d: %d %d %d %d %d %d %d %d | %ld %ld %ld\n", a,
               a / 8, a % 8, a / 7, a % 7, a / -8, a % -8, a / -7, a % -7,
               la / 16, la % 16, la / -1000);
        for (j = 0; j < NV; j++) {
            int b = vals[j];
            if (b == 0) continue;
            acc = acc * 31 + a / b + 7 * (a % b) + (la / b) % 1000;
        }
        printf("  casts %d %d %u %u %d %d %u\n", (signed char)(a * 37), (short)(a * 3001),
               (unsigned char)a, (unsigned short)(a * 3), (int)((double)a * 2.75),
               (signed char)(float)(a % 300), (unsigned)(a * -3) > 100u);
    }
    printf("acc %ld\n", acc);
    return 0;
}
