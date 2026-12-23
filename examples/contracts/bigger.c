typedef unsigned int u32;
_Static_assert(sizeof(u32) == 4, "RV32 ILP32");

//@ rv2lean bigger: result == max(a0, a1)
u32 bigger(u32 x, u32 y) {
    return x > y ? x : y;
}
