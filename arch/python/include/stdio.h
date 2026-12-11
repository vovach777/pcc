#ifndef _PCC_PY_STDIO_H
#define _PCC_PY_STDIO_H
#define NULL 0
/* потоки -- номера: их понимает libc-подмножество в сгенерированном коде */
#define stdout 1
#define stderr 2
#define EOF (-1)
int printf(char *fmt, ...);
int fprintf(int f, char *fmt, ...);
int putchar(int c);
int getchar(void);
#endif
