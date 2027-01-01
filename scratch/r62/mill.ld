SECTIONS {
  . = 0x8000; .ratio : { *(.ratio) } :a
  . = 0x8008; .sieve : { *(.sieve) } :a
  . = 0x8014; .tally (NOLOAD) : { *(.tally) } :a
  . = 0x9000; .trim : { *(.trim) } :b
  . = 0xb000; .rodata : { *(.rodata .rodata.*) } :d
  . = 0x20000; .text : { *(.text .text.*) } :t
  /DISCARD/ : { *(.eh_frame .comment .riscv.attributes .llvm_addrsig .note.*) }
}
PHDRS { a PT_LOAD FLAGS(6); b PT_LOAD FLAGS(6); d PT_LOAD FLAGS(4); t PT_LOAD FLAGS(5); }
