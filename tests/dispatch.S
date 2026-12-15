# A mutable table with a repeated target. The checker must follow RAM.
.data
.balign 4
.globl handlers
.type handlers,@object
handlers:
  .word plus_one, save_word, plus_one
.size handlers,.-handlers

.text
.globl choose
.type choose,@function
choose:
  addi sp,sp,-16
  sw ra,12(sp)
  andi t0,a1,1
  slli t0,t0,2
  lui t1,%hi(handlers)
  addi t1,t1,%lo(handlers)
  add t0,t0,t1
  lw ra,0(t0)
  jalr ra,0(ra)
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size choose,.-choose

.globl plus_one
.type plus_one,@function
plus_one:
  addi a0,a0,1
  ret
.size plus_one,.-plus_one

.globl save_word
.type save_word,@function
save_word:
  sw a0,0(a2)
  ret
.size save_word,.-save_word

.globl indirect
.type indirect,@function
indirect:
  addi sp,sp,-16
  sw ra,12(sp)
  mv ra,a1
.globl call_site
call_site:
  jalr ra,-4(ra)
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size indirect,.-indirect

.globl from_record
.type from_record,@function
from_record:
  lw t1,8(a1)
.globl tail_site
tail_site:
  jr t1
.size from_record,.-from_record
