ENTRY(app_main)
PHDRS {
  text PT_LOAD FLAGS(5);
  constants PT_LOAD FLAGS(4);
  data PT_LOAD FLAGS(6);
}
uart_tx_one_char = 0x40000068;
SECTIONS {
  .text 0x42010000 : { *(.text .text.*) } :text
  .rodata 0x3c010000 : { *(.rodata .rodata.* .srodata*) } :constants
  .data 0x3fc90000 : { *(.data .data.* .sdata .sdata.*) } :data
  .bss (NOLOAD) : { *(.bss .bss.* .sbss .sbss.*) } :data
  /DISCARD/ : { *(.comment .note* .eh_frame .riscv.attributes) }
}
