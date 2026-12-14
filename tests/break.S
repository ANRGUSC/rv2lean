# Nested countdown. The inner loop either exhausts its count or breaks
# at the threshold, with different accumulator updates before the join.
.text
.globl visit
visit:
.Louter:
  beq a1,zero,.Lreturn
  mv t0,a2
.Linner:
  beq t0,zero,.Lnormal
  beq t0,a3,.Lbreak
  addi t0,t0,-1
  addi a0,a0,1
  j .Linner
.Lnormal:
  addi a0,a0,10
  j .Ljoin
.Lbreak:
  addi a0,a0,20
.Ljoin:
  addi a1,a1,-1
  j .Louter
.Lreturn:
  ret
