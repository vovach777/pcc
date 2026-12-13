#ifndef _PCC_PY_STRING_H
#define _PCC_PY_STRING_H
int strlen(char *s);
int strcmp(char *a, char *b);
int strncmp(char *a, char *b, int n);
char *strchr(char *s, int c);
char *strstr(char *h, char *n);
int strcspn(char *s, char *set);
char *strdup(char *s);
long strtol(char *s, char **endp, int base);
long long strtoll(char *s, char **endp, int base);
void *memcpy(void *d, void *s, unsigned long n);
void *memset(void *d, int c, unsigned long n);
#endif
