/* A kiln: n tiles get a tint that rises by one, then a fixed stamp byte. */
typedef unsigned char u8;
typedef unsigned int u32;

__attribute__((noinline))
u32 kiln_glaze(u8 *tiles, u8 *stamp, u32 n, u32 tint)
{
    for (u32 i = 0; i < n; i++)
        tiles[i] = (u8)(tint + i);
    u32 heat = 0x51, ash = 0xC0DE;
    for (u32 r = 0; r < 400; r++) {
        heat = heat * 13 + ash;
        ash ^= heat >> 11;
        ash += 0x1F;
    }
    *stamp = (u8)(heat + ash);
    return n;
}
