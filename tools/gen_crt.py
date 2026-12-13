#!/usr/bin/env python3
"""Встроить общее stdio-ядро (crt/stdio.py из cpyast) в cc2.python.c.

    python3 tools/gen_crt.py <path/to/crt/stdio.py> cc2/cc2.python.c

Между маркерами BEGIN/END GENERATED CRT в cc2.python.c пишется функция
emit_crt(): она печатает исходник ядра одной Python-строкой _CRT_SRC.
Сгенерированная программа исполняет его в отдельном модуле (_crt), чтобы
имена ядра не пересекались с C-именами программы (`_xxx`).
Повторный прогон на том же stdio.py даёт тот же cc2.python.c.
"""
import hashlib
import sys
from pathlib import Path

BEGIN = "/* BEGIN GENERATED CRT -- tools/gen_crt.py, не править руками */"
END = "/* END GENERATED CRT */"
CHUNK = 96


def c_lit(s):
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif " " <= ch <= "~":
            out.append(ch)
        else:
            raise SystemExit(f"gen_crt: non-ASCII char {ch!r} in repr")
    return '"' + "".join(out) + '"'


def main():
    if len(sys.argv) != 3:
        sys.stderr.write("usage: gen_crt.py <crt/stdio.py> <cc2.python.c>\n")
        return 2
    src = Path(sys.argv[1]).read_text(encoding="utf-8")
    compile(src, "crt/stdio.py", "exec")
    digest = hashlib.sha256(src.encode()).hexdigest()[:16]
    line = "_CRT_SRC = " + ascii(src) + "\n"
    pieces = [line[i:i + CHUNK] for i in range(0, len(line), CHUNK)]
    body = [BEGIN,
            f"/* crt/stdio.py sha256:{digest} */",
            "static void emit_crt(void)",
            "{",
            "\tstatic const char *src[] = {"]
    body += [f"\t\t{c_lit(p)}," for p in pieces]
    body += ["\t\t0",
             "\t};",
             "\tint i;",
             "\tfor (i = 0; src[i]; i++)",
             "\t\tfputs(src[i], stdout);",
             "}",
             END]
    path = Path(sys.argv[2])
    text = path.read_text(encoding="utf-8")
    block = "\n".join(body)
    if BEGIN in text:
        a = text.index(BEGIN)
        b = text.index(END) + len(END)
        text = text[:a] + block + text[b:]
    else:
        anchor = "static void emit_runtime(void)"
        a = text.index(anchor)
        text = text[:a] + block + "\n\n" + text[a:]
    path.write_text(text, encoding="utf-8")
    print(f"gen_crt: {len(src)} B of crt/stdio.py -> emit_crt() ({len(pieces)} chunks)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
