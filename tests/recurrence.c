typedef unsigned int word;
word recurrence(word x, word n, word z) {
    while (n != 0) {
        x = x*x + z;
        --n;
    }
    return x;
}
