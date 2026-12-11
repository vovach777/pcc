#ifndef _PCC_PY_STDIO_H
#define _PCC_PY_STDIO_H
#define NULL 0
/* потоки -- номера: их понимает libc-подмножество в сгенерированном коде */
#define stdin 0
#define stdout 1
#define stderr 2
#define EOF (-1)
typedef int FILE;
int printf(char *fmt, ...);
int fprintf(int f, char *fmt, ...);
int sprintf(char *buf, char *fmt, ...);
int snprintf(char *buf, int n, char *fmt, ...);
int sscanf(char *s, char *fmt, ...);
int putchar(int c);
int getchar(void);
int fopen(char *name, char *mode);
int fclose(int f);
char *fgets(char *buf, int n, int f);
int fputc(int c, int f);
int fputs(char *s, int f);
int fwrite(void *p, int sz, int n, int f);
int fflush(int f);
#endif
