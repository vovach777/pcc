# Замеры генератора cc2.python (Claude)

* `fib_loop.c` -- fib(22) + цикл 300000 итераций, код выхода 191.
* `addr_mix.c` -- взятые адреса локалов/параметров, long long через указатель,
  массив в рекурсии, unsigned char/short, FNV; вывод сверяется с gcc
  (`addr_mix.expected`).
* `time_main.py prog.py` -- время `_main()` без старта Python и импортов.

Сборка программы: `cpp -I arch/python/include x.c > x.i`,
`cc/ccom/python-unknown-linux-cc0 x.i x.ir`, `./cc2.python.exe x.ir > x.py`.

| | master a352f85 | локалы в переменных |
|---|---|---|
| fib_loop, `_main()` | 0.26 с | 0.084 с |
| self-host (cc2 на своём IR) | 4.0 с | 2.7 с |
