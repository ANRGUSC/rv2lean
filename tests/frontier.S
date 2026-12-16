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
