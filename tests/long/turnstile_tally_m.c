/* A turnstile with m gates: n <= m gates are numbered, then a fixed tally word is stored. */
typedef unsigned char u8;
typedef unsigned int u32;

__attribute__((noinline))
u32 turnstile_tally_m(u8 *gates, u32 *tally, u32 n, u32 m)
{
    for (u32 i = 0; i < n; i++)
        gates[i] = (u8)i;
    u32 a = 0x2468, b = 0x13579;
    for (u32 r = 0; r < 500; r++) {
        if (a < b) {
            a = (a << 3) + 0x35;
            b ^= a;
        } else {
            a -= b;
            b = b * 5 + 0x4D1;
        }
    }
    *tally = a ^ b;
    return m - n;
}
