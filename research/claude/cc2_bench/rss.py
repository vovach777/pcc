import subprocess, sys, time
# пиковый RSS ребёнка: VmHWM из /proc перед выходом (maxrss наследуется от лаунчера)
wrap = "import runpy,sys,atexit\natexit.register(lambda: sys.stderr.write([l for l in open('/proc/self/status') if l.startswith('VmHWM')][0]))\nsys.argv=sys.argv[1:]\nrunpy.run_path(sys.argv[0], run_name='__main__')\n"
for f in sys.argv[2:]:
    best = 9e9
    for i in range(3):
        t = time.time()
        r = subprocess.run([sys.executable, '-c', wrap, f, sys.argv[1]], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        best = min(best, time.time() - t)
    print(f, round(best, 2), 's', r.stderr.strip().splitlines()[-1])
