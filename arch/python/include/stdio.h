#ifndef _PCC_PY_STDIO_H
#define _PCC_PY_STDIO_H
#define NULL 0
/* FILE* -- номер потока общего stdio-ядра crt/stdio.py (как в cpyast):
 * 1 stdin, 2 stdout, 3 stderr, fopen даёт 4 и дальше, 0 -- ошибка */
typedef struct _pcc_FILE FILE;
#define stdin ((FILE *)1)
#define stdout ((FILE *)2)
#define stderr ((FILE *)3)
#define EOF (-1)
#define BUFSIZ 65536
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2
int printf(char *fmt, ...);
int fprintf(FILE *f, char *fmt, ...);
int sprintf(char *buf, char *fmt, ...);
int snprintf(char *buf, unsigned long n, char *fmt, ...);
int sscanf(char *s, char *fmt, ...);
int putchar(int c);
int getchar(void);
int puts(char *s);
FILE *fopen(char *name, char *mode);
int fclose(FILE *f);
char *fgets(char *buf, int n, FILE *f);
int fputc(int c, FILE *f);
int putc(int c, FILE *f);
int fgetc(FILE *f);
int getc(FILE *f);
int ungetc(int c, FILE *f);
int fputs(char *s, FILE *f);
unsigned long fread(void *p, unsigned long sz, unsigned long n, FILE *f);
unsigned long fwrite(void *p, unsigned long sz, unsigned long n, FILE *f);
int fflush(FILE *f);
int feof(FILE *f);
int ferror(FILE *f);
void clearerr(FILE *f);
int fseek(FILE *f, long off, int whence);
long ftell(FILE *f);
void rewind(FILE *f);
#endif
