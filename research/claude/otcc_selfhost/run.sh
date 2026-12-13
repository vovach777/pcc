#!/bin/sh
# otcc_py.c (13.5 тыс. строк C), собранный pcc, собирает сам себя; сверка с gcc.
#   sh research/claude/otcc_selfhost/run.sh <путь к репо otcc_py> [флаги cc2]
set -e
OTCC=${1:?usage: run.sh <otcc_py repo> [cc2 flags]}; shift
HERE=$(cd "$(dirname "$0")" && pwd); P=$HERE/../../..
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cp "$OTCC/otcc_py.c" "$W/"; cp "$HERE/otcc_wrap.c" "$W/otcc_wrap.c"
gcc -O2 -w "$W/otcc_wrap.c" -o "$W/ref" && "$W/ref" < "$W/otcc_py.c" > "$W/ref.py"
"$P/cc/cpp/python-unknown-linux-cpp" -I "$P/arch/python/include" "$W/otcc_wrap.c" > "$W/o.i"
"$P/cc/ccom/python-unknown-linux-cc0.exe" "$W/o.i" "$W/o.ir" 2>/dev/null
"$P/cc2.python.exe" "$@" "$W/o.ir" > "$W/otcc.py"
s=$(date +%s.%N); python3 "$W/otcc.py" < "$W/otcc_py.c" > "$W/out.py"; e=$(date +%s.%N)
cmp "$W/out.py" "$W/ref.py" && echo "otcc via pcc: SAME as gcc  $(wc -c < "$W/otcc.py") B  $(echo "$e - $s" | bc) s"
