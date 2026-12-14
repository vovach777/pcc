#!/usr/bin/env python
"""Сверка pcc-python против gcc.

Цепочка: cc0 → cc2.python → program.py, gcc → exe → exit-код.
Сравнение: вывод программы (mod 256) против exit-кода gcc (mod 256).
"""
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def _bin(*parts):
    base = os.path.join(HERE, *parts)
    cands = (base + ".exe", base) if os.name == "nt" else (base, base + ".exe")
    for p in cands:
        if os.path.exists(p):
            return p
    return cands[0]


CC0 = _bin("cc", "ccom", "python-unknown-linux-cc0")
GEN = _bin("cc2.python")

CASES = [
    ("return-const", "int main(void){return 3;}"),
    ("mul-sub", "int main(void){int a=7;int b=5;return a*b-2;}"),
    ("long-add", "int main(void){long a=100000;long b=200000;return a+b;}"),
    ("unsigned-mod", "int main(void){unsigned a=7;return a%4;}"),
    ("neg-div", "int main(void){return -7/2;}"),
    ("shift", "int main(void){int a=6;return a<<2;}"),
    ("or-and", "int main(void){int a=12;int b=10;return a|b;}"),
    ("cmp", "int main(void){int a=5;return a>3;}"),
    ("ll-add", "int main(void){long long a=1;long long b=2;return a+b;}"),
    ("nested", "int main(void){int a=2;int b=3;return (a+b)*(a-b)+1;}"),
    ("if-else", "int main(void){int a=5; if(a>3) return 1; else return 2;}"),
    ("while", "int main(void){int a=0; while(a<5) a=a+1; return a;}"),
    ("while-sum", "int main(void){int i=1;int s=0; while(i<=10){s=s+i;i=i+1;} return s;}"),
    ("char-add", "int main(void){char a=100;char b=100;return a+b;}"),
    ("uchar-add", "int main(void){unsigned char a=200;unsigned char b=100;return a+b;}"),
    ("short-add", "int main(void){short a=10000;short b=20000;return a+b;}"),
    ("char-trunc", "int main(void){int a=300;char c=a;return c;}"),
    ("float-mul", "int main(void){float a=1.5f;float b=2.5f;return (int)(a*b);}"),
    ("float-round", "int main(void){float a=16777216.0f;a=a+1;return a==16777216;}"),
    ("float-cmp", "int main(void){float a=0.5f;return a<1.0f;}"),
    ("float-store", "int main(void){float a=1.25f;float b=a*2;return (int)b;}"),
    ("float-to-double", "int main(void){float f=0.1f;double d=f;"
                        "return d==0.10000000149011612;}"),
    ("double-to-float", "int main(void){double d=0.1;float f=d;return f==0.1f;}"),
    ("double-prec", "int main(void){double d=16777216.0;d=d+1;return d==16777217;}"),
    ("double-div", "int main(void){double a=1.0;double b=3.0;"
                   "return (int)(a/b*1000000);}"),
    ("double-to-int", "int main(void){double d=-2.9;return (int)d;}"),
    ("mixed-add", "int main(void){float f=1.5f;double d=2.25;return (int)(f+d);}"),
    ("float-int-mix", "int main(void){int i=3;float f=0.5f;return (int)(i+f);}"),
    ("float-while", "int main(void){float x=1.0f;int n=0;while(x<100){x=x*2;n=n+1;}"
                    "return n;}"),
    ("float-sizeof", "int main(void){return sizeof(float)*10+sizeof(double);}"),
    # указатели: адрес -- индекс в HEAP, &x = fb-off
    ("ptr-write", "int main(void){int x=5;int *p=&x;*p=7;return x;}"),
    ("ptr-read", "int main(void){int x=6;int *p=&x;return *p;}"),
    ("ptr-sizeof", "int main(void){int x;int *p=&x;return sizeof(p);}"),
    ("ptr-null", "int main(void){int *p=0;return p==0;}"),
    ("arr-sum", "int main(void){int a[3];a[0]=1;a[1]=2;a[2]=3;int *p=a;return *(p+1)+a[2];}"),
    ("arr-idx", "int main(void){int a[4];int i=0;while(i<4){a[i]=i*i;i=i+1;}return a[3];}"),
    ("ptr-inc", "int main(void){int a[3];a[0]=10;a[1]=20;a[2]=30;int *p=a;p=p+1;return *p;}"),
    ("ptr-diff", "int main(void){int a[3];int *p=a;int *q=&a[2];return q-p;}"),
    ("ptr-cmp", "int main(void){int a[2];int *p=a;int *q=&a[1];return p<q;}"),
    ("ptr-elem", "int main(void){int a[2];int *p=&a[1];a[1]=42;return *p;}"),
    ("ptr-swap", "int main(void){int x=1;int y=2;int *p=&x;int *q=&y;int t=*p;*p=*q;*q=t;return x*10+y;}"),
    ("char-ptr", "int main(void){char c=65;char *p=&c;*p=*p+1;return c;}"),
    ("short-ptr", "int main(void){short s=1000;short *p=&s;*p=*p*2;return s;}"),
    ("uns-ptr", "int main(void){unsigned u=1;unsigned *p=&u;*p=*p<<31;*p=*p+*p;return *p;}"),
    ("float-ptr", "int main(void){float f=1.5f;float *p=&f;*p=*p*2;return (int)f;}"),
    ("double-ptr", "int main(void){double d=1.25;double *p=&d;*p=*p+1;return (int)(*p*100);}"),
    # вызовы функций: аргументы -- пары (смещение, значение), параметры в кадре
    ("call-add", "int add(int a,int b){return a+b;} int main(void){return add(2,3);}"),
    ("call-expr", "int add(int a,int b){return a+b;} int main(void){return add(add(1,2),add(3,4));}"),
    ("call-recur", "int fact(int n){if(n<2)return 1;return n*fact(n-1);} int main(void){return fact(5);}"),
    ("call-void", "void v(void){} int main(void){v();return 0;}"),
    ("call-unused-par", "int f(int a,int b){return b;} int main(void){return f(7,9);}"),
    ("call-fwd", "int g(int); int main(void){return g(4);} int g(int x){return x*x;}"),
    ("call-loop", "int f(int n){int i=0;int s=0;while(i<n){s=s+i*i;i=i+1;}return s;} int main(void){return f(10);}"),
    ("call-mutual", "int odd(int n); int even(int n){return n==0?1:odd(n-1);} int odd(int n){return n==0?0:even(n-1);} int main(void){return even(10);}"),
    ("call-param-types", "int f(char c,short s,long long q,unsigned u,double d,float g,int *p){return c+s+(int)q+(int)u+(int)d+(int)g+*p;} int main(void){int v=7;return f(1,2,3,4,5.5,6.5,&v);}"),
    ("call-double2", "double f(double a,double b){return a*b;} int main(void){return (int)f(1.5,2.5);}"),
    ("call-ptr-param", "void inc(int *p){*p=*p+1;} int main(void){int x=5;inc(&x);return x;}"),
    ("call-arr-param", "int sum(int *a,int n){int i=0;int s=0;while(i<n){s=s+a[i];i=i+1;}return s;} int main(void){int a[3];a[0]=1;a[1]=2;a[2]=3;return sum(a,3);}"),
    ("call-char-param", "int f(char c){return c*2;} int main(void){return f(100);}"),
    ("call-ll-param", "long long f(long long q){return q>>64;} int main(void){return f(1LL<<70);}"),
    ("call-float-param", "float f(float x){return x*2;} int main(void){return (int)f(1.5f);}"),
    ("call-double-param", "double f(double x){return x+1;} int main(void){return (int)(f(1.25)*100);}"),
    ("call-many", "int f(int a,int b,int c,int d,int e,int g){return a+b+c+d+e+g;} int main(void){return f(1,2,3,4,5,6);}"),
    # локалы и параметры -- переменные Python (cc0 -xtemps); со взятым адресом -- слот кадра
    ("addr-param", "void inc(int *p){*p=*p+1;} int f(int a,int b){inc(&a);inc(&b);inc(&a);return a*10+b;} int main(void){return f(1,2);}"),
    ("addr-ll-local", "void m3(long long *p){*p=*p*3+1;} int main(void){long long q=7;m3(&q);m3(&q);return (int)q;}"),
    ("addr-recur", "void inc(int *p){*p=*p+1;} int r(int d){int x=d;int a[3];a[0]=d;if(d>0)r(d-1);inc(&x);return x-d+a[0];} int main(void){return r(5);}"),
    ("arr-and-scalars", "int g(int *p){return *p;} int main(void){int a=1;int arr[4];int b=2;int c;arr[a&3]=5;c=g(&b);arr[1]=arr[1]+7;return a+arr[1]+c;}"),
    ("call-unused-ll", "int f(int u,long long v,char c,int x){return x+c;} int main(void){return f(1,2,3,40);}"),
    ("uchar-short-local", "int main(void){unsigned char uc=250;short sh=32000;uc+=10;sh+=1000;return uc+(sh&255);}"),
    ("float-div0", "int main(void){float z=0.0f;float one=1.0f;float x=one/z;float n=z/z;return (x>1e30f)*10+(n!=n)+(-one/z<-1e30f)*100;}"),
    ("double-div0", "int main(void){double z=0.0;double x=1.0/z;return (x>1e300)+((0.0/z)!=(0.0/z))*2;}"),
    ("float-overflow", "int main(void){float b=3.0e38f;float x=b*10.0f;return x>b;}"),
    ("uns-cmp-lazy", "int main(void){unsigned a=0;return ((a-1)>5u)+((a-1)/2>5u)*2;}"),
    ("malloc-free-loop", "void *malloc(unsigned long n);void free(void *p);void *realloc(void *p,unsigned long n);int main(void){int i,s=0;int *p;for(i=0;i<20000;i++){p=malloc(64);p[0]=i;s+=p[0]&1;free(p);}p=malloc(8);p[0]=5;p=realloc(p,4000);p[999]=7;return (s==10000)+p[0]*10+p[999]*100;}"),
    ("ull-to-float", "int main(void){unsigned long long u=0;u=u-1;float f=u;return (f>1e19f)+(f<2e19f)*2;}"),
    ("int-vs-ulong", "int main(void){int i=0-1;long l=0-1;unsigned u=1;return (i<1UL)+(l<1UL)*2+(i<u)*4+(i<1L)*8+((unsigned long)(i<1UL))*16;}"),
    ("ll-is-64", "int main(void){long long a=1;a=a<<62;unsigned long long b=0;b=b-1;return (sizeof(long long)==8)+(a>0)*2+((b>>63)==1)*4;}"),
    ("compl-and", "int main(void){unsigned b=0x0f0f,c=0x3333,d=0x5555;return (int)(((b&c)|(~b&d))&255);}"),
    ("fnv-hash", "unsigned h(char *s){unsigned x=2166136261u;while(*s){x^=(unsigned char)*s++;x*=16777619u;}return x;} int main(void){return h(\"hello\")%251;}"),
]

# Модель, которой обязана следовать каждая программа (спецификация, не кодоген):
#   регистр -- bigint (беззнаковый -- 150 бит), заворот только при записи/приведении.
N_INT, N_LONG, N_LLONG = 32, 64, 64   # LP64
N_UNS = N_INT       # unsigned традиционный: ширина как у знакового


def W(x, b):
    x &= (1 << b) - 1
    return x - (1 << b) if x & (1 << (b - 1)) else x


def U(x, b):
    return x & ((1 << b) - 1)


# gcc здесь не эталон: эти программы выходят за пределы его 32/64-битных типов.
# Ожидаемое значение -- полное (программа печатает результат main целиком).
MODEL_CASES = [
    ("bigint-mul", "int a=1000000;int b=1000000;return (a*b)/1000000;", 1000000),
    ("bigint-to-long", "int a=1000000;int b=1000000;long p;p=a*b;return p/1000000;", 1000000),
    ("store-wrap-int", "int a=1000000;int b=1000000;a=a*b;return a;", W(10**12, N_INT)),
    ("store-wrap-long", "long p;int a=1000000;p=a*a*a*a;return p<0;", int(W(10**24, N_LONG) < 0)),
    ("long-to-int", "long p;int a=1000000;p=a*a*a;return p;", W(W(10**18, N_LONG), N_INT)),
    ("store-wrap-ll", "long long p;int a=1000000;p=a;int i=0;while(i<4){p=p*p*a;i=i+1;}return p;",
     W(10 ** 186, N_LLONG)),
    ("cast-int-of-big", "int a=1000000;long p;p=a*a;return (int)p;", W(10**12, N_INT)),
    ("uns-32-shift", "unsigned a=1;a=a<<40;return a;", 0),
    ("uns-32-hi", "unsigned a=1;a=a<<31;return a>>31;", 1),
    ("ull-64-hi", "unsigned long long a=1;a=a<<60;return (a>>40)==(1<<20);", 1),
    ("uns-32-wrap", "unsigned a=1;a=a<<31;a=a+a;return a;", 0),
    ("ull-64-wrap", "unsigned long long a=1;a=a<<63;a=a+a;return a>0;", 0),
    ("uns-vs-neg", "int a=0-1;unsigned b=1;return a>b;", 1),
    ("uns-to-signed", "unsigned a=1;a=(a<<100)+12345;return (int)a;", 12345),
    ("uns-to-signed-neg", "unsigned a=1;a=a<<31;return (int)a;", W(2**31, N_INT)),
    ("trunc-div", "int a=0-7;return a/2;", -3),
    ("trunc-mod", "int a=0-7;return a%2;", -1),
    ("uchar-wrap", "unsigned char c=255;c=c+1;return c;", 0),
    ("short-wrap", "short s=32767;s=s+1;return s;", -32768),
    # ленивая маска: промежуточное значение шире N, маска -- в точке наблюдения
    ("lazy-big-mul", "unsigned a=1;a=a<<31;unsigned b=a*a;return b<2;",
     int(U(2**62, N_UNS) < 2)),
    ("lazy-neg-uns", "unsigned a=0;a=a-1;return a>>31;",
     int(U(-1, N_UNS) >> 31)),
    # возврат -- приведение к типу функции "как при присваивании"
    ("ret-wrap-call", "return f(50000)<0;} int f(int a){return a*a;", int(W(50000**2, N_INT) < 0)),
    ("ll-ptr", "long long v=1;long long *p=&v;*p=*p<<40;return *p>0;", 1),
    # libc-подмножество цели python
    ("libc-string", 'char *s="hello";char *d=strdup(s);d[0]=72;return strlen(d)*10+strcmp(s,d);', 82),
    ("libc-strtol", 'return strtol("ff",0,16);', 255),
    ("libc-strchr", 'char *strchr(char *s,int c);char *s="abc";return strchr(s,98)-s;', 1),
    ("libc-snprintf", 'char b[32];snprintf(b,32,"%d-%s",7,"ok");return b[0];', ord('7')),
    ("libc-sscanf", 'int a;int b;sscanf("12 34","%d %d",&a,&b);return a+b;', 46),
    ("libc-realloc", 'int *p=malloc(4);p[0]=41;p=realloc(p,8);return p[0]+1;', 42),
    ("sizeof", "return sizeof(char)*1000000+sizeof(short)*10000+sizeof(int)*100+sizeof(long long)*1+sizeof(unsigned)*100000000;",
     1 * 1000000 + 2 * 10000 + 4 * 100 + 8 + 4 * 100000000),
    ("assign-in-cond", 'long long v; int i=3, s=0; while((v = i - 1) >= 0){s += (int)v; i -= 1;} return s;', 3),
    ("libc-sscanf-star", 'char nm[32]; int r=sscanf("1 2 3 4 5 foo","%*d %*d %*d %*d %*d %31s",nm); return r*100 + nm[0];', 202),
]


def run_py(name, src, tmp):
    """cc0 -> cc2.python -> python. Возвращает напечатанное целое или None."""
    csrc = os.path.join(tmp, "case.c")
    ir = os.path.join(HERE, "case.ir")
    py = os.path.join(HERE, "case.py")
    with open(csrc, "w") as f:
        f.write(src + "\n")
    r = subprocess.run([CC0, csrc, ir], capture_output=True)
    if r.returncode:
        print(f"FAIL(cc0) {name}: {r.stderr[:120]}")
        return None
    r = subprocess.run([GEN, ir], capture_output=True, text=True)
    if r.returncode:
        print(f"FAIL(gen) {name}: {r.stderr[:120]}")
        return None
    with open(py, "w") as f:
        f.write(r.stdout)
    env = dict(os.environ, PCC_ECHO_RESULT='1')
    r = subprocess.run([sys.executable, py], capture_output=True, text=True,
                       env=env)
    if "Traceback" in r.stderr:
        print(f"FAIL(run) {name}: {r.stderr[-200:]}")
        return None
    # результат main: напечатан харнессом (PCC_ECHO_RESULT), иначе код возврата
    for stream in (r.stderr, r.stdout):
        try:
            return int(stream.strip().splitlines()[-1])
        except (ValueError, IndexError):
            pass
    return r.returncode


CPP = _bin("cc", "cpp", "python-unknown-linux-cpp")
INC = os.path.join(HERE, "arch", "python", "include")
PROGS = os.path.join(HERE, "tests", "py")


def run_prog(path, tmp):
    """Целая программа с заголовками: cpp -> cc0 -> cc2.python -> python
    против gcc; сравниваются stdout и код возврата. None -- совпало,
    иначе строка с причиной."""
    base = os.path.join(tmp, "prog")
    # без strict aliasing: pcc-python его не использует, а тесты читают
    # буферы char через приведённые указатели
    r = subprocess.run(["gcc", "-O2", "-fno-strict-aliasing", "-w", path,
                        "-o", base + ".exe", "-lm"],
                       capture_output=True)
    if r.returncode:
        return "gcc: " + r.stderr.decode(errors="replace")[:120]
    g = subprocess.run([base + ".exe"], capture_output=True)
    with open(base + ".i", "wb") as f:
        r = subprocess.run([CPP, "-I", INC, path], stdout=f, stderr=subprocess.PIPE)
    if r.returncode:
        return "cpp: " + r.stderr.decode(errors="replace")[:120]
    r = subprocess.run([CC0, base + ".i", base + ".ir"], capture_output=True)
    if r.returncode:
        return "cc0: " + r.stderr.decode(errors="replace")[:120]
    with open(base + ".py", "wb") as f:
        gcmd = [GEN, base + ".ir"]
        r = subprocess.run(gcmd, stdout=f, stderr=subprocess.PIPE)
    if r.returncode:
        return "gen: " + r.stderr.decode(errors="replace")[:120]
    p = subprocess.run([sys.executable, base + ".py"], capture_output=True)
    if p.stdout != g.stdout or p.returncode != g.returncode:
        return "py rc=%d gcc rc=%d out %s" % (p.returncode, g.returncode,
               "same" if p.stdout == g.stdout else "differs: " + p.stdout[:80].decode(errors="replace"))
    return None


def main():
    tmp = tempfile.mkdtemp()
    ok = bad = 0
    print("-- сверка с gcc (переполнения нет) --")
    for name, src in CASES:
        pv = run_py(name, src, tmp)
        if pv is None:
            bad += 1
            continue
        exe = os.path.join(tmp, "case.exe")
        csrc = os.path.join(tmp, "case.c")
        r = subprocess.run(["gcc", "-O2", csrc, "-o", exe], capture_output=True)
        if r.returncode:
            print(f"FAIL(gcc) {name}: {r.stderr[:120]}")
            bad += 1
            continue
        r = subprocess.run([exe])
        gv = r.returncode & 0xFF
        pv &= 0xFF
        if pv == gv:
            print(f"ok   {name:<12} py={pv} gcc={gv}")
            ok += 1
        else:
            print(f"FAIL {name:<12} py={pv} gcc={gv}")
            bad += 1

    print("-- модель: bigint ALU, unsigned 150, заворот при записи --")
    for name, src, want in MODEL_CASES:
        pv = run_py(name, "int main(void){" + src + "}", tmp)
        if pv is None:
            bad += 1
        elif pv == want:
            print(f"ok   {name:<16} py={pv}")
            ok += 1
        else:
            print(f"FAIL {name:<16} py={pv} want={want}")
            bad += 1

    print("-- программы tests/py/*.c: вывод и код возврата против gcc --")
    for fn in sorted(os.listdir(PROGS)):
        if not fn.endswith(".c"):
            continue
        why = run_prog(os.path.join(PROGS, fn), tmp)
        if why is None:
            print(f"ok   {fn}")
            ok += 1
        else:
            print(f"FAIL {fn}: {why}")
            bad += 1

    for junk in ("case.ir", "case.py"):
        try:
            os.remove(os.path.join(HERE, junk))
        except OSError:
            pass
    print(f"----\npass={ok} fail={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
