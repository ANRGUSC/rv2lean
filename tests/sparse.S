.text
.globl remote
.type remote,@function
remote:
    beqz a0, .Learly
    addi sp, sp, -16
    sw ra, 12(sp)
    jal ra, helper
    lw ra, 12(sp)
    addi sp, sp, 16
    ret
.Learly:
    ret
.size remote, .-remote

.space 4096, 0xff
.type helper,@function
helper:
    addi a0, a0, 7
    ret
.size helper, .-helper
