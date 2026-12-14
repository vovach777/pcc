/* Приведённые указатели сразу разыменуются: ->поле структуры, [i], составное
 * присваивание; указатель, сохранённый в переменную, -- обычный. */
#include <stdio.h>
struct hdr { short a; int b; };
static unsigned char buf[32];
int main(void){
  int k; int *q; long s = 0;
  for (k = 0; k < 32; k++) buf[k] = (unsigned char)(k * 37 + 1);
  for (k = 0; k < 8; k++) {
    s += ((struct hdr *)(buf + k))->b;
    s += ((int *)(buf + 1))[k % 3];
    ((struct hdr *)(buf + 3))->b += k;
    *(unsigned short *)(buf + 7 + k) ^= 0x5a5a;
  }
  q = (int *)(buf + 4);   /* stored: aligned access assumed */
  printf("%ld %d\n", s, *q);
  return 0;
}
