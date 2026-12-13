#!/usr/bin/env python3
"""Дифференциальный фаззер графа переходов: gcc против pcc (структурный cc2).

Генерирует случайные C-функции из if/else, while, for, do-while, switch
(с провалом и default в середине), break/continue, goto вперёд и назад
(с бюджетом шагов), return из глубины, && / || с побочными эффектами,
сравнения double с NaN. Каждый шаг пишет в след tr = tr*31 + id.
Вывод программы gcc и pcc сверяется побайтно.

    python3 research/claude/cfg_fuzz/cfg_fuzz.py [число программ] [seed]
"""
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PCC = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
CPP = os.path.join(PCC, "cc", "cpp", "python-unknown-linux-cpp")
CC0 = os.path.join(PCC, "cc", "ccom", "python-unknown-linux-cc0.exe")
CC2 = os.path.join(PCC, "cc2.python.exe")
INC = os.path.join(PCC, "arch", "python", "include")


class Gen:
    def __init__(self, rnd):
        self.r = rnd
        self.sid = 0
        self.labels = []

    def nid(self):
        self.sid += 1
        return self.sid

    def cond(self, depth=0):
        r = self.r
        k = r.randrange(9 if depth < 2 else 6)
        v = r.choice("abxy")
        c = r.randint(-3, 6)
        if k == 0:
            return f"{v} < {c}"
        if k == 1:
            return f"{v} >= {c}"
        if k == 2:
            return f"{v} == {c}"
        if k == 3:
            return f"st({self.nid()}) % 3 != 0"
        if k == 4:
            return f"!({v} > {c})"
        if k == 5:
            return f"d {r.choice(['<', '<=', '>', '>=', '==', '!='])} {c}.5"
        if k == 6:
            return f"({self.cond(depth + 1)}) && ({self.cond(depth + 1)})"
        if k == 7:
            return f"({self.cond(depth + 1)}) || ({self.cond(depth + 1)})"
        return f"!({self.cond(depth + 1)})"

    def simple(self):
        r = self.r
        v = r.choice("abxy")
        k = r.randrange(4)
        if k == 0:
            return f"{v} = {v} + st({self.nid()});"
        if k == 1:
            return f"{v} -= {r.randint(1, 3)}; st({self.nid()});"
        if k == 2:
            return f"st({self.nid()} + {v});"
        return f"if (--budget < 0) return (int)tr;"

    def block(self, depth, inloop, insw, n=None):
        r = self.r
        out = []
        n = n if n is not None else r.randint(1, 4)
        for _ in range(n):
            out.append(self.stmt(depth, inloop, insw))
        return "{ " + " ".join(out) + " }"

    def stmt(self, depth, inloop, insw):
        r = self.r
        if depth > 3:
            return self.simple()
        k = r.randrange(14)
        g = f"g{self.nid()}"
        if k <= 2:
            return self.simple()
        if k == 3:
            s = f"if ({self.cond()}) {self.block(depth + 1, inloop, insw)}"
            if r.random() < 0.6:
                s += f" else {self.block(depth + 1, inloop, insw)}"
            return s
        if k == 4:
            return (f"{{ int {g} = {r.randint(1, 5)}; while ({g}-- > 0 && ({self.cond()})) "
                    f"{self.block(depth + 1, True, False)} }}")
        if k == 5:
            # свой счётчик на каждый цикл; его значение после цикла -- в след
            return (f"{{ int {g}; for ({g} = {r.randint(0, 2)}; {g} < {r.randint(0, 6)}; {g}++) "
                    f"{self.block(depth + 1, True, False)} y += {g}; }}")
        if k == 6:
            return (f"{{ int {g} = {r.randint(1, 4)}; do "
                    f"{self.block(depth + 1, True, False)} while (--{g} > 0 && ({self.cond()})); }}")
        if k == 7:
            cases = r.sample(range(-1, 7), r.randint(1, 4))
            parts = []
            dpos = r.randrange(len(cases) + 1) if r.random() < 0.7 else -1
            for ci, cv in enumerate(cases):
                if ci == dpos:
                    parts.append("default:")
                parts.append(f"case {cv}: st({self.nid()});")
                parts.append(self.stmt(depth + 1, inloop, True))
                if r.random() < 0.6:
                    parts.append("break;")
            if dpos == len(cases):
                parts.append(f"default: st({self.nid()});")
            return f"switch ({r.choice('abxy')}) {{ {' '.join(parts)} }}"
        if k == 8 and (inloop or insw):
            return f"if ({self.cond()}) break;"
        if k == 9 and inloop:
            return f"if ({self.cond()}) {{ st({self.nid()}); continue; }}"
        if k == 10:
            return f"if ({self.cond()}) return st({self.nid()});"
        if k == 11 and self.labels:
            return f"if ({self.cond()}) goto {r.choice(self.labels)};"
        if k == 12 and depth == 0:
            lab = f"L{self.nid()}"
            self.labels.append(lab)
            return f"{lab}: if (--budget < 0) return (int)tr; st({self.nid()});"
        return self.simple()

    def func(self, name):
        self.labels = []
        body = []
        for _ in range(self.r.randint(3, 8)):
            body.append(self.stmt(0, False, False))
        labs = " ".join(f"{l}: st({self.nid()});" for l in [])
        return (f"static int {name}(int a, int b, double d) {{\n"
                f"    int x = a, y = b, i = 0, j = 0;\n"
                f"    {' '.join(body)}\n"
                f"    return x * 7 + y + i + j;\n}}\n")


def program(seed):
    rnd = random.Random(seed)
    g = Gen(rnd)
    fns = [g.func(f"f{k}") for k in range(3)]
    calls = []
    for a in (-2, 0, 1, 3, 5):
        for b in (-1, 2, 4):
            for k in range(3):
                d = "nan" if a == 1 else f"{a}.0 / {b + 1}.0"
                # порядок вычисления аргументов printf не задан -- результат заранее
                calls.append(f'budget = 200; r = f{k}({a}, {b}, {d}); printf("%d %u\\n", r, tr);')
    return ("#include <stdio.h>\n"
            "static unsigned tr; static int budget;\n"
            "static int st(int x) { tr = tr * 31u + (unsigned)x; return x; }\n"
            "static double nan;\n"
            + "".join(fns) +
            "int main(void) {\n volatile double z = 0.0; int r; nan = z / z;\n "
            + "\n ".join(calls) + "\n return 0;\n}\n")


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, timeout=60, **kw)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    seed0 = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    bad = 0
    tails = 0           # сколько общих хвостов ушло в "if pc == e" (покрытие)
    with tempfile.TemporaryDirectory(prefix="cfgfuzz_") as w:
        for s in range(seed0, seed0 + n):
            src = program(s)
            c = os.path.join(w, "p.c")
            open(c, "w").write(src)
            g = run(["gcc", "-O0", "-w", c, "-o", os.path.join(w, "g")])
            if g.returncode:
                print("gcc failed", s, g.stderr.decode()[:300])
                bad += 1
                continue
            try:
                ref = run([os.path.join(w, "g")]).stdout
            except subprocess.TimeoutExpired:
                print("seed", s, "gcc timeout -- skip")
                continue
            i = os.path.join(w, "p.i")
            ir = os.path.join(w, "p.ir")
            with open(i, "wb") as f:
                f.write(run([CPP, "-I", INC, c]).stdout)
            r0 = run([CC0, i, ir])
            if r0.returncode:
                print("cc0 failed", s, r0.stderr.decode()[:300])
                bad += 1
                continue
            for flag in ([], ["-nosharedtail"], ["-nostruct"]):
                cp = run([CC2, "-stats", *flag, ir])
                py = cp.stdout
                if not flag:
                    m = re.search(rb"\xd0\xbe\xd0\xb1\xd1\x89\xd0\xb8\xd1\x85 \xd1\x85\xd0\xb2\xd0\xbe\xd1\x81\xd1\x82\xd0\xbe\xd0\xb2 (\d+)", cp.stderr)
                    if m:
                        tails += int(m.group(1))
                pf = os.path.join(w, "p.py")
                open(pf, "wb").write(py)
                try:
                    got = run([sys.executable, pf])
                    gout, grc, gerr = got.stdout, got.returncode, got.stderr
                except subprocess.TimeoutExpired:
                    gout, grc, gerr = b"", -1, b"timeout"
                if gout != ref or grc:
                    bad += 1
                    keep = os.path.join(HERE, f"fail_{s}{flag[0].replace('-', '_') if flag else ''}.c")
                    open(keep, "w").write(src)
                    print(f"seed {s} {flag or 'struct'}: MISMATCH -> {keep}",
                          gerr.decode()[-300:])
                    break
    print(f"cfg_fuzz: {n} programs, bad={bad}, shared tails={tails}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
