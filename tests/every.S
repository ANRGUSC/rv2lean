# Entry points for the every-caller theorem.
.section .text
.option norelax

.globl null_jump
.type null_jump,@function
null_jump:
  jr t1
.size null_jump,.-null_jump

# Returns to a1, not to its caller. Certified with a1 = 0 without the flag.
.globl null_link
.type null_link,@function
null_link:
  mv ra, a1
  ret
.size null_link,.-null_link

.globl twice
.type twice,@function
twice:
  slli a0, a0, 1
  ret
.size twice,.-twice

# Spills ra on one of two paths that depend on loaded data.
.globl either
.type either,@function
either:
  lw a1, 0(a0)
  beqz a1, 1f
  addi sp, sp, -16
  sw ra, 12(sp)
  sw a1, 8(sp)
  mv a0, a1
  call twice
  lw a1, 8(sp)
  lw ra, 12(sp)
  addi sp, sp, 16
1:
  ret
.size either,.-either

# The store may hit the saved return address. Only separate states qualify.
.globl around
.type around,@function
around:
  addi sp, sp, -16
  sw ra, 12(sp)
  sw zero, 0(a0)
  call twice
  lw ra, 12(sp)
  addi sp, sp, 16
  ret
.size around,.-around

# A leaf whose certificate uses the sparse image: a loop over linked words.
.globl last
.type last,@function
last:
  lw a1, 0(a0)
  beqz a1, 1f
  mv a0, a1
  j last
1:
  ret
.size last,.-last
