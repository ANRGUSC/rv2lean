.text
.globl product
.type product,@function
product:
    mul t0, a0, a1
    li t1, 157
    bne t0, t1, .Lbad
    ret
.Lbad:
    jalr zero, t2, 0
.size product, .-product

.globl packet
.type packet,@function
packet:
    lw t0, 8(a0)
    lbu t1, 5(t0)
    mul t1, t1, t1
    li t2, 38809
    bne t1, t2, .Lbad2
    ret
.Lbad2:
    jalr zero, t3, 0
.size packet, .-packet
