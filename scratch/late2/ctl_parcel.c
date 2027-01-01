/* Parcels: how many go on the belt before the weight limit is passed. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int ctl_parcel(const unsigned char *weight, unsigned int n,
                        unsigned int limit)
{
    unsigned int total = 0, i;

    ONE_ROUND
    for (i = 0; i < n; i++) {
        total += weight[i];
        if (total > limit)
            return i;
    }
    return n;
}
