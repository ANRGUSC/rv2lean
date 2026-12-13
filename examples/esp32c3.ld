PHDRS { text PT_LOAD FLAGS(5); }
SECTIONS {
  . = 0x42010000;
  .text : { *(.text .text.*) } :text
  /DISCARD/ : { *(.comment .note* .eh_frame .riscv.attributes) }
}
