int fib(int n){ return n < 2 ? n : fib(n-1) + fib(n-2); }
int main(void){ int i, s = 0; for (i = 0; i < 300000; i++) s += i & 7; return (fib(22) + s) & 255; }
