#!/usr/bin/env python3
"""Печать деревьев IR pcc (строки '"') с отступами: irtree.py file.ir [func]"""
import sys
LEAF = {2, 4, 5, 6, 7, 8, 47}
BIN = set(range(10, 20)) | set(range(25, 36)) | {48, 49, 50, 55, 41, 43, 45, 53, 39, 40}
NOARG = {}
def main():
    lines = open(sys.argv[1]).read().split('\n')
    fn = sys.argv[2] if len(sys.argv) > 2 else None
    on = fn is None
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('!'):
            on = fn is None or ln.split()[-1] == fn
            if on: print(ln)
            i += 1; continue
        if not ln.startswith('"'):
            if on and ln[:1] in '^%#': print(ln)
            i += 1; continue
        def rec(d):
            nonlocal i
            s = lines[i]; i += 1
            op = int(s.split()[1])
            if on: print('  ' * d + s[2:])
            if op in LEAF: return
            rec(d + 1)
            if op in BIN: rec(d + 1)
        rec(1)
main()
