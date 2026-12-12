# Замеры генератора cc2.python (Claude)

* `fib_loop.c` -- fib(22) + цикл 300000 итераций, код выхода 191.
* `addr_mix.c` -- взятые адреса локалов/параметров, long long через указатель,
  массив в рекурсии, unsigned char/short, FNV; вывод сверяется с gcc
  (`addr_mix.expected`).
* `time_main.py prog.py` -- время `_main()` без старта Python и импортов.

Сборка программы: `cpp -I arch/python/include x.c > x.i`,
`cc/ccom/python-unknown-linux-cc0 x.i x.ir`, `./cc2.python.exe x.ir > x.py`.

| | master a352f85 | локалы в переменных | + mmap-куча, float без numpy | bytearray-куча, .bss десятично |
|---|---|---|---|---|
| fib_loop, `_main()` | 0.26 с | 0.084 с | 0.083 с | |
| fib_loop, весь запуск | 0.34 с | 0.20 с | 0.10 с | |
| пустая программа | 0.13 с | 0.13 с | 0.02 с | |
| self-host, время | 2.9-4.0 с | 2.7 с | 1.5 с | 1.4 с |
| self-host, пик RSS (VmHWM) | 1.04 ГиБ | | 55 МиБ | 143 МиБ |

`rss.py <аргумент> prog.py ...` -- время и VmHWM процесса (maxrss
наследуется от запускающего, ему верить нельзя).
