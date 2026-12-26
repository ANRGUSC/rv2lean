.text
.type choose,@function
junk:                       # Nothing reaches these words. They do not decode.
    unimp
    csrr a0, cycle
.size junk, .-junk
.globl choose
choose:
    addi sp, sp, -16
    sw ra, 12(sp)
    li a2, 2
    bltu a2, a0, .Ldefault
    slli a2, a0, 2
    lui a3, %hi(table)
    addi a3, a3, %lo(table)
    add a2, a2, a3
    lw a2, 0(a2)
    jr a2
.Ldirect:
    call far
    j .Ldefault
.Lcallback:
    lui a5, %hi(handler)
    lw a5, %lo(handler)(a5)
    jalr a5
.Ldefault:
    lw ra, 12(sp)
    addi sp, sp, 16
    ret
.Ltail:
    lw ra, 12(sp)
    addi sp, sp, 16
    tail far
.size choose, .-choose

.space 4096, 0xff
.type far,@function
far:
    addi a0, a0, 7
    ret
.size far, .-far
.type twice,@function
twice:
    add a0, a0, a0
    ret
.size twice, .-twice
.type lost,@function
lost:
    tail absent
.size lost, .-lost
.type odd,@function
odd:
    csrr a0, cycle
    ret
.size odd, .-odd

.section .rodata,"a"
.p2align 2
table:
    .word .Ldirect, .Lcallback, .Ltail
.data
handler:
    .word twice
