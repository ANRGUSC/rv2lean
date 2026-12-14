// An independent signed-byte reduction with XOR as the accumulator update.
int checksum(const signed char *a, const signed char *b, unsigned *result, int n) {
    unsigned total = 0;
    for (int i = 0; i < n; ++i) {
        total ^= (unsigned) (a[i] * b[i]);
    }
    *result = total;
    return 0;
}
