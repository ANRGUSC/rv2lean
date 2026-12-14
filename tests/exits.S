# Two distinct returns and two back edges to one loop header.
.text
.globl walk
walk:
.Ltest:
  beq a1,zero,.Lfinish
  beq a0,zero,.Learly
  andi a3,a1,1
  beq a3,zero,.Leven
  div a0,a0,a2
  addi a1,a1,-1
  j .Ltest
.Leven:
  rem a0,a0,a2
  addi a1,a1,-1
  j .Ltest
.Learly:
  li a0,77
  ret
.Lfinish:
  addi a0,a0,3
  ret
