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
.space 400
.type distant,@function
distant:
  ret
.size distant,.-distant
