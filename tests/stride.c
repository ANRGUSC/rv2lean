// RV32IM regression outside the ESP32 corpus. The order of pointer updates
// and the error path differ from the ESP-DSP implementations.
int combine(signed char *x, signed char *y, signed char *z, int n,
            int dx, int dy, int dz, int shift) {
    if (!x || !y || !z) return 9;
    for (int i = 0; i < n; i++) {
        *z = (*x + *y) >> shift;
        y += dy;
        x += dx;
        z += dz;
    }
    return 0;
}
