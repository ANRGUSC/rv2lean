typedef unsigned word;
__attribute__((noinline)) word square(word x) {
    return x * x;
}
__attribute__((noinline)) word blend(word x) {
    return x * x + x;
}
word pipeline(word x) {
    return square(blend(square(x + 3)) ^ 7) + 9;
}
word shared(word x) {
    word y = square(x);
    word z = blend(y);
    return square(z ^ x) + y + x;
}
