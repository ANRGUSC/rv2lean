.text
.globl bump
.type bump,@function
bump:
  j worker
.size bump,.-bump

.type worker,@function
worker:
  addi sp,sp,-16
  sw ra,12(sp)
  jal ra,update
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size worker,.-worker

.type update,@function
update:
  lw a1,0(a0)
  addi a1,a1,2
  sw a1,0(a0)
  ret
.size update,.-update

.globl uncertain
.type uncertain,@function
uncertain:
  lw a0,0(a0)
  beqz a0,1f
  jal zero,worker
1:
  ret
.size uncertain,.-uncertain

.globl remote
.type remote,@function
remote:
  j distant
.size remote,.-remote
.space 800
.type distant,@function
distant:
  ret
.size distant,.-distant

.globl apply_both
.type apply_both,@function
apply_both:
  addi sp,sp,-16
  sw ra,12(sp)
  call countbits
  lui t0,%hi(countbits)
  addi t0,t0,%lo(countbits)
  jalr ra,0(t0)
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size apply_both,.-apply_both

.type countbits,@function
countbits:
  li t1,0
1:
  srli a0,a0,1
  addi t1,t1,1
  bnez a0,1b
  mv a0,t1
  ret
.size countbits,.-countbits

.globl callback
.type callback,@function
callback:
  addi sp,sp,-16
  sw ra,12(sp)
.globl callback_site
callback_site:
  jalr ra,0(a1)
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size callback,.-callback

.globl join_store
.type join_store,@function
join_store:
  addi sp,sp,-16
  sw ra,12(sp)
  lbu t0,0(a0)
  beqz t0,1f
  sw a0,0(a1)
  j 2f
1:
  sw a1,4(a1)
2:
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size join_store,.-join_store

.globl unsafe_join
.type unsafe_join,@function
unsafe_join:
  addi sp,sp,-16
  sw ra,12(sp)
  lbu t0,0(a0)
  beqz t0,1f
  sb a1,13(sp)
1:
  lw ra,12(sp)
  addi sp,sp,16
  ret
.size unsafe_join,.-unsafe_join
