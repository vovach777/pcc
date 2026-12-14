#!/bin/sh
# TinyCC (arm64-кросс) через pcc: cpp -> cc0 -> cc2.python.
# usage: run.sh [pcc dir] [tinycc dir] [workdir]
P=${1:-/home/claude/pcc}
T=${2:-/home/claude/tinycc}
W=${3:-/tmp/tcc_pcc}
mkdir -p "$W"
set -e
# предопределения как у драйвера pcc для linux/amd64 (cc/cc/cc.c,
# os/inc/amd64.h): Python-таргет -- тоже LP64, заголовки glibc x86_64;
# __GNUC_MINOR__=2: иначе glibc включает __float128 (bits/floatn.h)
set -- -D__STDC__=1 -D__linux__ -D__ELF__ -D__x86_64__ -D__x86_64 -D__amd64__ -D__amd64 \
 -D__LP64__ -D_LP64 -D__GNUC__=4 -D__GNUC_MINOR__=2 -D__GNUC_PATCHLEVEL__=1 \
 -D__USER_LABEL_PREFIX__= -D__REGISTER_PREFIX__= \
 -D__STDC_VERSION__=199901L -D__STDC_HOSTED__=1 \
 -D__SCHAR_MAX__=127 -D__SHRT_MAX__=32767 -D__INT_MAX__=2147483647 \
 -D__LONG_MAX__=0x7fffffffffffffffL -D__LONG_LONG_MAX__=0x7fffffffffffffffLL \
 -D__CHAR_BIT__=8 -D__SIZEOF_INT__=4 -D__SIZEOF_LONG__=8 \
 -D__SIZEOF_LONG_LONG__=8 -D__SIZEOF_POINTER__=8 -D__SIZEOF_SHORT__=2 \
 -D__SIZEOF_FLOAT__=4 -D__SIZEOF_DOUBLE__=8 -D__SIZEOF_SIZE_T__=8 \
 "-D__WCHAR_TYPE__=int" -D__SIZEOF_WCHAR_T__=4 "-D__WINT_TYPE__=unsigned int" \
 "-D__SIZE_TYPE__=unsigned long" "-D__PTRDIFF_TYPE__=long" \
 -D__ORDER_LITTLE_ENDIAN__=1234 -D__ORDER_BIG_ENDIAN__=4321 \
 -D__BYTE_ORDER__=__ORDER_LITTLE_ENDIAN__ \
 -D__FLOAT_WORD_ORDER__=__ORDER_LITTLE_ENDIAN__ \
 -DTCC_TARGET_ARM64 -DONE_SOURCE=1 -DCONFIG_TCC_STATIC=1 \
 -DCONFIG_TCC_SEMLOCK=0 '-DTCC_GITHASH="pcc"' \
 '-DCONFIG_SYSROOT="/usr/aarch64-linux-gnu"' '-DCONFIG_TCC_CRTPREFIX="{R}/lib"' \
 '-DCONFIG_TCC_LIBPATHS="{R}/lib:{B}"' \
 '-DCONFIG_TCC_SYSINCLUDEPATHS="{B}/include:{R}/include"' \
 '-DCONFIG_TCC_CROSSPREFIX="arm64-"' \
 -I"$T" -I"$T/include" -I/usr/include -I/usr/include/x86_64-linux-gnu
"$P/cc/cpp/python-unknown-linux-cpp" "$@" "$T/tcc.c" "$W/tcc.i" < /dev/null
echo "cpp ok: $(wc -l < "$W/tcc.i") lines"
"$P/cc/ccom/python-unknown-linux-cc0" "$W/tcc.i" "$W/tcc.ir"
echo "cc0 ok: $(wc -c < "$W/tcc.ir") B IR"
"$P/cc2.python.exe" -use-libpy "$W/tcc.ir" > "$W/tcc_pcc.py"
echo "cc2 ok: $(wc -c < "$W/tcc_pcc.py") B"
set +e
export PYTHONPATH="${CPYAST:-/home/claude/cpyast}${PYTHONPATH:+:$PYTHONPATH}"
[ -x "$T/arm64-tcc" ] || { echo "нет $T/arm64-tcc (make cross-arm64) -- сравнение пропущено"; exit 0; }
# tests2: объекты arm64 от эталонного arm64-tcc и от tcc_pcc.py -- байт в байт
same=0; diff=0; both=0; bad=""
cd "$T/tests/tests2"
for f in *.c; do
  b=${f%.c}
  gcc -E -P -w -I. -I../.. "$f" -o "$W/$b.i" 2>/dev/null || continue
  "$T/arm64-tcc" -nostdinc -c "$W/$b.i" -o "$W/$b.r.o" >/dev/null 2>&1 && rr=0 || rr=$?
  timeout 300 python3 "$W/tcc_pcc.py" -nostdinc -c "$W/$b.i" -o "$W/$b.p.o" >/dev/null 2>&1 && rp=0 || rp=$?
  if [ $rr -ne 0 ] && [ $rp -ne 0 ]; then both=$((both+1)); continue; fi
  if [ $rr -eq $rp ] && cmp -s "$W/$b.r.o" "$W/$b.p.o"; then same=$((same+1)); else diff=$((diff+1)); bad="$bad $b"; fi
done
echo "tests2: same=$same diff=$diff both_fail=$both${bad:+  diff:$bad}"
# самокомпиляция tcc.c (тот же .i, что у эталона; путь входа пишется в объект)
cd "$W"
cp tcc.i self.i
"$T/arm64-tcc" -nostdinc -w -c self.i -o self.r.o
s=$(date +%s); python3 tcc_pcc.py -nostdinc -w -c self.i -o self.p.o; e=$(date +%s)
cmp -s self.r.o self.p.o && echo "self: same ($((e - s)) s)" || echo "self: DIFF ($((e - s)) s)"
