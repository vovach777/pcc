/* Невыровненные обращения всех ширин сразу через приведённый указатель
 * (*(T *)(buf + k): фронтенд читает и пишет по байтам, CAN_UNALIGN):
 * через указатели со сдвигом 0..7 в буфере char, запись и чтение,
 * знаковые и беззнаковые, double; плюс рост кучи между обращениями. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char buf[64];
int main(void) {
    int k, i;
    unsigned long h = 1469598103934665603UL;
    for (k = 0; k < 8; k++) {
        memset(buf, 0, sizeof buf);
        *(short *)(buf + k) = (short)(-1234 - k);
        *(unsigned short *)(buf + 16 + k) = (unsigned short)(60000 + k);
        *(int *)(buf + 24 + k) = -123456789 + k;
        *(long *)(buf + 32 + k) = -1234567890123L * (k + 1);
        *(double *)(buf + 48 + k) = 1.5 + k;
        printf("%d %u %d %ld %g |", *(short *)(buf + k), *(unsigned short *)(buf + 16 + k),
               *(int *)(buf + 24 + k), *(long *)(buf + 32 + k), *(double *)(buf + 48 + k));
        for (i = 0; i < 64; i++) h = (h ^ buf[i]) * 1099511628211UL;
        printf(" %lu\n", h);
    }
    {
        /* рост кучи: много malloc, указатели живут через рост */
        int **v = malloc(200 * sizeof *v), s = 0;
        for (i = 0; i < 200; i++) { v[i] = malloc(4000 + i); v[i][i % 50] = i * 7; }
        for (i = 0; i < 200; i++) s += v[i][i % 50];
        printf("heap %d\n", s);
    }
    return 0;
}
