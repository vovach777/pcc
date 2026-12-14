import sys, runpy, re
out = open(sys.argv[1], 'w')
mod = sys.argv[2]
sys.argv = [mod] + sys.argv[3:]
def norm(n):
    return n.lstrip('_')
skip = re.compile(r'^(ld|st|lds|al)\d|^_?(heap|HEAP)')
def prof(frame, ev, arg):
    if ev == 'call':
        c = frame.f_code
        if c.co_filename.endswith(mod.split('/')[-1]):
            n = norm(c.co_name)
            if len(n) > 3 and not n.startswith(('ld','st','cstr','mem')):
                a = [v for v in frame.f_locals.values() if isinstance(v,int) and -1000 < v < 100000]
                out.write(n + ' ' + ' '.join(map(str, a[:3])) + '\n')
    elif ev == 'return':
        c = frame.f_code
        if c.co_filename.endswith(mod.split('/')[-1]) and isinstance(arg, int) and -1000 < arg < 100000:
            n = norm(c.co_name)
            if len(n) > 3 and not n.startswith(('ld','st','cstr','mem')):
                out.write('  ret ' + n + ' ' + str(arg) + '\n')
sys.setprofile(prof)
try:
    runpy.run_path(mod, run_name='__main__')
except SystemExit:
    pass
sys.setprofile(None)
out.close()
