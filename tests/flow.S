# Exercise a top-tested loop with two direct calls and multiple spills.
# x9 is kept live across calls and the helper branches on each iteration.
.text
.globl apply_twice
apply_twice:
  addi sp, sp, -16
  sw ra, 12(sp)
  sw s1, 8(sp)
  mv s1, a1
.Ltest:
  bge zero, s1, .Lend
  jal ra, .Lhalve
  jal ra, .Lhalve
  addi s1, s1, -1
  j .Ltest
.Lend:
  lw s1, 8(sp)
  lw ra, 12(sp)
  addi sp, sp, 16
  ret
.Lhalve:
  beq a0, zero, .Ldone
  srli a0, a0, 1
.Ldone:
  ret
