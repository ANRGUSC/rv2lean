/* Controls for unrolling: all prove without loop summaries. */
typedef unsigned u; typedef unsigned char b;
/* a mark for each day, no more days than a second number allows, then 1600 turns of a mill that no day changes */
u mill(u days, b mark, u limit, b *book) {
  u x = 7;
  for (u d = 0; d < days; d++) { book[d] = mark; __asm__("" : : : "memory"); }
  for (u j = 0; j < 1600; j++) { x = 5 * x + 1; __asm__("" : "+r"(x)); }
  return x;
}
/* the same with a shorter mill and a count of all marks so far, which the result doesn't need: it is proved for any value of that count */
u seen;
u mill_seen(u days, b mark, u limit, b *book) {
  u x = 7;
  seen += mark;
  for (u d = 0; d < days; d++) { book[d] = mark; __asm__("" : : : "memory"); }
  for (u j = 0; j < 1250; j++) { x = 5 * x + 1; __asm__("" : "+r"(x)); }
  return x;
}
/* yeast in a jar: 16 feedings an hour, each turns x grams into 5x + 1 */
u jar(u hours) {
  u x = 7;
  for (u h = 0; h < hours; h++) for (u j = 0; j < 16; j++) { x = 5 * x + 1; __asm__("" : "+r"(x)); }
  return x;
}
