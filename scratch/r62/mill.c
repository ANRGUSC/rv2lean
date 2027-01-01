/* Own attack functions for the review of pull request 62. Not for merging. */
#define S(x) __attribute__((section(x), used))
S(".ratio") unsigned ratio = 3;
S(".sieve") unsigned char sieve[6] = {10, 20, 30, 40, 50, 60};
S(".tally") unsigned tally[2] = {0, 0};
S(".trim") unsigned trim[4] = {5, 6, 7, 8};
const unsigned char husk[16] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
typedef unsigned char u8;
unsigned cc2lean_weigh(u8 n) { return ratio * n + sieve[1]; }                                  /* needs two sections of four */
unsigned cc2lean_fork(u8 n) { unsigned r = n; if (*(volatile unsigned *)&trim[2]) { __asm__("" : "+r"(r)); r += 1; } else { __asm__("" : "+r"(r)); r = r * 5 + 2; } return r; }   /* branches on a start value, and the sides differ */
unsigned cc2lean_corner(u8 n) { return *(volatile unsigned *)&ratio == 0x12345678u ? n : n + 1u; }        /* wrong for one start value of 2^32 */
unsigned cc2lean_same(u8 n) { unsigned r = n; if (*(volatile unsigned *)&ratio & 1) { __asm__("" : "+r"(r)); r = r * 3; } else { __asm__("" : "+r"(r)); r = r + r; r += n; } return r; }  /* both ways give 3n */
unsigned cc2lean_first(u8 n) { *(volatile unsigned *)&ratio = n; return *(volatile unsigned *)&ratio + 4; }       /* writes, then reads its own value */
unsigned cc2lean_pick(u8 n) { return sieve[n & 3]; }                                           /* an index with four values */
unsigned cc2lean_zero(u8 n) { return tally[1] + n; }                                           /* needs the zero-filled section */
unsigned cc2lean_sink(u8 n) { return (*(volatile unsigned *)&trim[3] & 0) + n + 9u; }              /* the value is dropped */
unsigned cc2lean_late(u8 n) { unsigned t = *(volatile unsigned *)&tally[0]; tally[0] = t + n; return *(volatile unsigned *)&tally[0] - t; }    /* counts up, returns the step */
unsigned cc2lean_fixed(u8 n) { return ((const volatile u8 *)husk)[5] + n; }                     /* a constant only */
unsigned cc2lean_gap(u8 n) { unsigned a = 0x8005; __asm__("" : "+r"(a)); return *(volatile u8 *)a + n; }   /* reads a byte of padding between two sections */
