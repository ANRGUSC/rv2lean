/* Knitting: a row of n stitches followed by its mirror image. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int knit_row(unsigned int edge, unsigned int yarn, unsigned int n,
                      unsigned char *row)
{
    unsigned int base, twist, i;

    if (edge == 0) {                /* plain */
        base = yarn;
        twist = 0;
    } else if (edge == 1) {         /* rib */
        row[80] = (unsigned char)yarn;
        base = yarn + 15u;
        twist = 1;
    } else {                        /* lace */
        row[82] = (unsigned char)edge;
        base = yarn >> 1;
        twist = 4;
    }
    ONE_ROUND
    for (i = 0; i < n; i++)
        row[i] = (unsigned char)((base ^ i) + twist);
    ONE_ROUND
    for (i = 0; i < n; i++)
        row[n + i] = row[n - 1u - i];
    return 2u * n + twist;
}
