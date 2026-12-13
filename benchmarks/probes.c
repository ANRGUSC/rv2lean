#include "../examples/kernels.c"

u32 constant(u32 x) { return x ^ 0x1badb002u; }
u32 eight(u32 a,u32 b,u32 c,u32 d,u32 e,u32 f,u32 g,u32 h) {
    return (a+b) ^ (c+d) ^ (e+f) ^ (g+h);
}
int divide(int x, int y) { return x/y; }
int remainder(int x, int y) { return x%y; }
int high(int x, int y) { return (int)(((long long)x*y)>>32); }
u32 read_word(const u32 *p) { return p[1]+3; }
u32 read_pair(const u8 *p) { return p[0]+p[1]; }
u32 sum_bytes(const u8 *p,u32 n) {
    u32 s=0;
    while(n--) s += *p++;
    return s;
}
u32 recurrence(u32 x,u32 n,u32 z) { while(n--) x=x*x+z; return x; }
__attribute__((noinline)) u32 affine(u32 x) { return (x*3)^7; }
u32 compose(u32 x) { return affine(x)+5; }
u32 indirect(u32 x, u32 (*fn)(u32)) { return fn(x); }
