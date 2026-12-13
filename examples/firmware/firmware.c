typedef unsigned int word;
typedef unsigned char byte;
volatile const byte key[3] = {17, 42, 71};
volatile word counter = 5;
volatile word packets;
extern int uart_tx_one_char(byte);
__attribute__((noinline)) word mix_key(word x) { return x + key[1]; }
__attribute__((noinline)) word advance_counter(void) { return ++counter; }
__attribute__((noinline)) void tx_fifo(word x) { *(volatile word *)0x60000000 = x; }
__attribute__((noinline)) word echo(word x) { return x ^ 0x12345678; }
__attribute__((noinline)) word rom_tx(byte x) { return uart_tx_one_char(x) + 1; }
void app_main(void) {
    word x=advance_counter();
    tx_fifo(echo(mix_key(x)));
    packets=rom_tx((byte)x);
}
