"""Shared RV32 TLSF metadata for the initializer postcondition and LVGL layouts."""

CONTROL = 0x5000
BLOCK = 0x6000
POOL = BLOCK+4
LENGTH = 4096+8


def words():
    # Inserting a block updates the previous link of the null list node.
    result = {CONTROL+8: CONTROL, CONTROL+12: BLOCK, CONTROL+16: 1<<6}
    for i in range(10):
        result[CONTROL+20+4*i] = int(i==6)
    for n in range(320):
        result[CONTROL+60+4*n] = BLOCK if n==6*32 else CONTROL
    result.update({BLOCK+4: 4096|1, BLOCK+8: CONTROL, BLOCK+12: CONTROL,
                   BLOCK+4096+4: BLOCK, BLOCK+4096+8: 2})
    return result
