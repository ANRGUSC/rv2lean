typedef unsigned int u32;
typedef unsigned char u8;
_Static_assert(sizeof(u32) == 4, "RV32 ILP32");

u32 mix(u32 x, u32 y, u32 z) { return x * y + z; }
u32 bigger(u32 x, u32 y) { return x > y ? x : y; }

u32 square_n(u32 x, u32 n) {
    while (n != 0) { x *= x; --n; }
    return x;
}

u32 bump(u8 *p, u32 n) {
    u32 sum = 0;
    for (u32 i = 0; i < n; ++i) {
        p[i] = (u8)(p[i] + 1);
        sum += p[i];
    }
    return sum;
}

__attribute__((noinline)) u32 square(u32 x) { return x * x; }
u32 caller(u32 x) { return square(x) + 1; }

u32 nested(u32 x, u32 n, u32 m) {
    while (n != 0) {
        for (u32 j = 0; j < m; ++j) x = x*x + j;
        x ^= n;
        --n;
    }
    return x;
}
