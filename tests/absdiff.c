// Both paths subtract. This previously caused excessive kernel reduction.
unsigned absdiff(unsigned x, unsigned y) {
    return x > y ? x - y : y - x;
}
