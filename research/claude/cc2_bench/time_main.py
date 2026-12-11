"""Время одного вызова _main() программы от cc2.python, без запуска и импортов.

    python time_main.py prog.py      # лучшее из 5
"""
import sys
import time

src = open(sys.argv[1]).read().replace('if __name__ == "__main__":', 'if False:')
g = {'__name__': 'bench'}
exec(compile(src, sys.argv[1], 'exec'), g)
best = None
for _ in range(5):
    t = time.perf_counter()
    r = g['_main']()
    dt = time.perf_counter() - t
    best = dt if best is None else min(best, dt)
print(sys.argv[1], 'ret', r, 'best', round(best, 4), 's')
