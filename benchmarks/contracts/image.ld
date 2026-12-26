/* One final file per cohort function. RV2Lean's machine has zero-based data RAM and separate code, so data sits low
   and code sits outside RAM. 0x1000-0x8000 is left free for the stack and the regions of a call. */
SECTIONS {
  . = 0x8000;
  .data : { *(.data .data.* .sdata .sdata.*) } :data
  .bss : { *(.bss .bss.* .sbss .sbss.*) *(COMMON) } :data
  . = ALIGN(0x1000);
  .rodata : { *(.rodata .rodata.* .srodata .srodata.*) } :ro
  . = 0x10000000;
  .text : { *(.text .text.*) } :text
  /DISCARD/ : { *(.eh_frame .eh_frame.* .comment .llvm_addrsig .note .note.*) }
}
PHDRS { data PT_LOAD FLAGS(6); ro PT_LOAD FLAGS(4); text PT_LOAD FLAGS(5); }
