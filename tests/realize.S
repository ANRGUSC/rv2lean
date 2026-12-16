.text
.globl submit
.type submit,@function
submit:
    addi sp, sp, -16
    sw ra, 12(sp)
    lw t0, 0(a0)
    lw a0, 4(a0)
    jalr t0
    lw ra, 12(sp)
    addi sp, sp, 16
    ret
.size submit, .-submit

.globl countdown
.type countdown,@function
countdown:
    beqz a0, .Ldone
    addi sp, sp, -16
    sw ra, 12(sp)
    addi a0, a0, -1
    jal countdown
    lw ra, 12(sp)
    addi sp, sp, 16
.Ldone:
    ret
.size countdown, .-countdown
