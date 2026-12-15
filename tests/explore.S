.section .rodata
.balign 4
.globl dispatch_slot
dispatch_slot:
  .word increment
.text
.globl through_slot
.type through_slot,@function
through_slot:
  lui t0,%hi(dispatch_slot)
  lw t1,%lo(dispatch_slot)(t0)
  li a1,0
  jr t1
.size through_slot,.-through_slot
.globl increment
.type increment,@function
increment:
  addi a0,a0,1
  ret
.size increment,.-increment

.globl nested_tag
.type nested_tag,@function
nested_tag:
  lw t0,0(a0)
  lh t1,0(t0)
  bltz t1,1f
  lbu a0,0(t0)
  ret
1:
  jr a1
.size nested_tag,.-nested_tag

.globl indirect_only
.type indirect_only,@function
indirect_only:
  addi t0,a0,1
  jalr ra,0(a1)
  ret
.size indirect_only,.-indirect_only

.globl longer
.type longer,@function
longer:
  li t0,130
1:
  sb a1,0(a0)
  addi a0,a0,1
  addi t0,t0,-1
  bnez t0,1b
  ret
.size longer,.-longer
