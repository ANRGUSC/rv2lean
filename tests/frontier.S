.text
.globl overlap
.type overlap,@function
overlap:
    li t0, 0x12345678
    sw t0, 0(a0)
    li t1, 0x22
    sb t1, 1(a0)
    lw t2, 0(a0)
    li t3, 0x12342278
    bne t2, t3, .Lbad
    ret
.Lbad:
    ebreak
.size overlap, .-overlap

.globl invoke
.type invoke,@function
invoke:
    jr a1
.size invoke, .-invoke

.globl increment
.type increment,@function
increment:
    addi a0, a0, 1
    ret
.size increment, .-increment
.section .rodata
.balign 4
.word increment

.text
.globl fill
.type fill,@function
fill:
    li a2, 16404
    mv t1, a0
.Lloop:
    sb a1, 0(t1)
    addi a2, a2, -1
    addi t1, t1, 1
    bne a2, zero, .Lloop
    ret
.size fill, .-fill

.globl scatter
.type scatter,@function
scatter:
    li a2, 400
.Lstride:
    sw a1, 0(a0)
    addi a2, a2, -1
    addi a0, a0, 8
    bne a2, zero, .Lstride
    ret
.size scatter, .-scatter

.globl reduce
.type reduce,@function
reduce:
    li a2, 64
.Lsum:
    lw t0, 0(a0)
    add a1, a1, t0
    addi a2, a2, -1
    addi a0, a0, 4
    bne a2, zero, .Lsum
    ret
.size reduce, .-reduce

.globl transfer
.type transfer,@function
transfer:
    li a2, 64
.Lcopy:
    lbu t0, 0(a1)
    sb t0, 0(a0)
    addi a1, a1, 1
    addi a2, a2, -1
    addi a0, a0, 1
    bne a2, zero, .Lcopy
    ret
.size transfer, .-transfer

.globl rows
.type rows,@function
rows:
    li a3, 3
.Louter:
    li a2, 32
.Linner:
    sh a1, 0(a0)
    addi a2, a2, -1
    addi a0, a0, 2
    bne a2, zero, .Linner
    addi a3, a3, -1
    bne a3, zero, .Louter
    ret
.size rows, .-rows

.globl signedcopy
.type signedcopy,@function
signedcopy:
    li a2, 17
.Lsigned:
    lb t0, 0(a1)
    sb t0, 0(a0)
    addi a2, a2, -1
    addi a0, a0, 1
    addi a1, a1, 1
    bne a2, zero, .Lsigned
    ret
.size signedcopy, .-signedcopy

.globl multiplier
.type multiplier,@function
multiplier:
    li a1, 0xaaaaaaab
    mulhu a1, a0, a1
    srli a1, a1, 1
    srli a0, a0, 10
    add a0, a0, a1
    addi a0, a0, 2
    ret
.size multiplier, .-multiplier

.globl stream
.type stream,@function
stream:
    li a2, 16
    li a3, 37
    mv t1, a0
.Lpaint:
    sb a3, 0(t1)
    addi a2, a2, -1
    addi t1, t1, 1
    bne a2, zero, .Lpaint
    li a2, 16
    mv t1, a0
    mv t2, a1
.Lstream:
    lbu t0, 0(t1)
    sb t0, 0(t2)
    addi t1, t1, 1
    addi a2, a2, -1
    addi t2, t2, 1
    bne a2, zero, .Lstream
    lbu a4, 3(a1)
    bne a4, a3, .Lwrong
    ret
.Lwrong:
    ebreak
.size stream, .-stream
