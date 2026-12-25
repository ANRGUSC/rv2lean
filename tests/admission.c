/* Three behaviors that a single returning probe cannot represent together. */
unsigned walk(const unsigned *p, int n) {
  unsigned sum = 0;
  if (n <= 0)
    return 0;
  for (const unsigned *end = p + n; p < end; p++)
    sum ^= *p;
  return sum;
}

struct item { unsigned kind; const unsigned *data; };
unsigned pick(const struct item *x) {
  return x->kind == 7 ? x->data[1] : x->kind == 9 ? x->data[2] + 1 : 0;
}

typedef unsigned (*handler)(unsigned);
unsigned forward(handler f, unsigned x) { return f(x); }
