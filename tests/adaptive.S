.text
.globl threshold
.type threshold,@function
threshold:
    addi a1, zero, 73
    beq a0, a1, .Lok
    jalr zero, t0, 0
.Lok:
    addi a0, a0, 1
    ret
.size threshold, .-threshold
