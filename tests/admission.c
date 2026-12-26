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

/* The kind byte is read back from a word that was stored whole, and the flag
   write splits another word. A word descriptor alone leaves both unknown. */
struct token { unsigned at; unsigned char kind, flags; unsigned short count; };
unsigned token(struct token *p, unsigned char *flag) {
  volatile struct token t = *p;
  p->flags = 1;
  *flag = t.flags;
  if (t.kind == 96)
    return p->count;
  return t.count > 3 ? *(unsigned *)&p->kind : t.kind;
}

/* The increment reaches the counter through a second register. */
unsigned stride(const unsigned char *p, unsigned n) {
  unsigned sum = 0;
  n &= 31;
  __asm__(".option push\n.option norelax\n"
          "beqz %1, 2f\n li t1, 0\n"
          "1: add t0, %2, t1\n lbu t0, 0(t0)\n add %0, %0, t0\n"
          "addi t2, t1, 3\n mv t1, t2\n bltu t1, %1, 1b\n2:\n.option pop"
          : "+r"(sum) : "r"(n), "r"(p) : "t0", "t1", "t2", "memory");
  return sum;
}

/* The exit test reads a copy made at the loop head. Before the first pass that
   register belongs to the caller, so no measure may use it. */
unsigned scale(unsigned x) {
  x = (x & 0xffff) | 1;
  __asm__("1: mv t0, %0\n slli %0, %0, 3\n li t1, 4096\n bltu t0, t1, 1b" : "+r"(x) : : "t0", "t1");
  return x;
}

/* No sampled run may repeat the loop, yet its static measure is known. */
unsigned rare(const unsigned *p) {
  unsigned sum = 0;
  if (p[0] == 0x12345678)
    for (unsigned i = p[1] & 7; i; i--)
      sum += p[i];
  return sum;
}

/* The callee is only known from the word that a run loads. */
__attribute__((noinline)) static unsigned twice(unsigned x) { return 2*x; }
__attribute__((noinline)) static unsigned square(unsigned x) { return x*x; }
unsigned apply(unsigned x) {
  unsigned (*volatile op)(unsigned) = x & 1 ? twice : square;
  return op(x)+1;
}

/* Recursion to a depth that the argument bounds. */
unsigned descend(unsigned n) {
  if (!(n & 3))
    return 0;
  unsigned r = descend((n & 3)-1);
  __asm__("" : "+r"(r));
  return r+n;
}

/* The inner loop can return, or go on with the outer one in two ways. */
unsigned scan(const unsigned char *p, unsigned n) {
  unsigned full = 0;
  n &= 7;
  for (unsigned i = 0; i < n; i++, p += 4) {
    unsigned j = 0;
    for (; j < 4; j++) {
      if (p[j] == 255)
        return 100+i;
      if (!p[j])
        break;
    }
    if (j == 4)
      full++;
  }
  return full;
}

/* Parents lie anywhere, so no address order measures the walk. */
struct node { unsigned tag; struct node *parent; };
unsigned root(const struct node *p) {
  while (p->parent)
    p = p->parent;
  return p->tag;
}

/* The search can stop early. The measure still needs the rest of the list. */
const struct node *seek(const struct node *p, unsigned tag) {
  while (p && p->tag != tag)
    p = p->parent;
  return p;
}

/* Every run takes about 4,000 steps, more than one training run usually may. */
unsigned grind(unsigned x) {
  for (unsigned i = 0; i < 900; i++) {
    x = (x ^ i)*33;
    __asm__("" : "+r"(x));
  }
  return x;
}
