# PCC Python Backend Backlog

## Defects / C11 Compliance

- [ ] **Over-alignment (> 16 B) for `_Alignas(N)` / `__attribute__((aligned(N)))`** (`cc2/cc2.python.c` + `tinycc/pccir-gen.c`)
  - **Symptom**: `fb` (stack frame base), static objects (`sobj[i].addr`), and `malloc` (TLSF) are currently aligned to 16 bytes only. If C11 code requests `_Alignas(32)` or `_Alignas(64)` on a local or static object and checks `((uintptr_t)&x & (N - 1)) == 0`, the alignment > 16 B is not guaranteed in `HEAP`.
  - **Fix**:
    1. Respect `.align N` / `.balign N` per static object in `cc2.python.c` (`sobj[i].align`, default 16; `sobj[i].addr = (static_end + A - 1) & ~(A - 1)`).
    2. Emit max stack alignment per function (`$ @falign <fn> <A>`) from `pccir-gen.c` when `A > 16`, and align `fb` in function prolog (`fb = (SP + frame + A - 1) & ~(A - 1)`), saving old `SP` for epilog restore.
    3. Support `aligned_alloc(align, size)` / `posix_memalign` in `LibPy` (`libpy/alloc.py`) for dynamic alignments > 16 B.

## Maintenance & Optimizations

- [x] (done in cc170813) **Regenerate embedded standalone `LibPy` v2 in `cc2/cc2.python.c`** via `pcc/tools/gen_libpy.py` so standalone mode (without `-use-libpy`) includes v2 additions (`vsnprintf`, `errno_location`, `strto*`, `qsort`, `getenv`).
- [ ] **Eliminate redundant `CALL` argument copies (`t64+`) and `i++` temp shuffles** (`t1 = l128; t2 = t1; t1 = (t1 + 1); l128 = t1`).
- [ ] **Skip mask on non-promoted global loads (`op == 2`)** in `inrange()` when `type_fits(r->ty, ty)` holds (e.g. `t1 = (_VQ0[72]) & _M64` → `t1 = _VQ0[72]`).
