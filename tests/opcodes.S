# One encoding of each supported form. This is a translation test only.
.option norvc
.option norelax
.text
.globl entry
entry:
.Lstart:
  lui a0, 0x12345
  auipc a1, 0x54321
  jal ra, exit
  beq a0, a1, .Lstart
  bne a0, a1, exit
  blt a0, a1, .Lstart
  bge a0, a1, exit
  bltu a0, a1, .Lstart
  bgeu a0, a1, exit
  lb a0, -1(a1)
  lbu a0, 1(a1)
  lh a0, -2(a1)
  lhu a0, 2(a1)
  lw a0, -4(a1)
  sb a0, -1(a1)
  sh a0, 2(a1)
  sw a0, -4(a1)
  addi a0, a1, -2048
  slti a0, a1, 2047
  sltiu a0, a1, -1
  xori a0, a1, -1
  ori a0, a1, -1
  andi a0, a1, 127
  slli a0, a1, 31
  srli a0, a1, 1
  srai a0, a1, 31
  add a0, a1, a2
  sub a0, a1, a2
  sll a0, a1, a2
  slt a0, a1, a2
  sltu a0, a1, a2
  xor a0, a1, a2
  srl a0, a1, a2
  sra a0, a1, a2
  or a0, a1, a2
  and a0, a1, a2
  mul a0, a1, a2
  mulh a0, a1, a2
  mulhsu a0, a1, a2
  mulhu a0, a1, a2
  div a0, a1, a2
  divu a0, a1, a2
  rem a0, a1, a2
  remu a0, a1, a2
exit:
  ret
