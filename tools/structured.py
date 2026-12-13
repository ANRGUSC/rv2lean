"""Generate induction proofs from instruction shapes. A shape match is never evidence."""
from pathlib import Path
import re

class Layout:
    def __init__(self, base, program, offsets=None, widths=None):
        self.c = offsets is not None
        self.code = program
        self.pc = [base+i for i in offsets] if self.c else [base+4*i for i in range(len(program))]
        self.widths = widths or [4]*len(program)

    def fall(self, i):
        return f"C.fall {self.widths[i]}" if self.c else "next"

    def advance(self, i, t, proof):
        addr = hex(self.pc[i])
        if self.c:
            advance = f"C.advance {addr} {t} rfl rfl (by decide) (by {proof}) (by decide)"
        else:
            advance = f"advance {addr} {i} {t} rfl rfl (by decide) (by rfl) (by {proof})"
        return advance

    def step(self, i, t, proof="rfl"):
        advance = self.advance(i, t, proof)
        return f"refine onward {t} (fun _ => {advance}) rfl ?_"

    def branch(self, i, s, test, take, hyp):
        delta = self.code[i].args[-1]
        dest = hex(self.pc[i]+delta)
        d = str(delta) if delta >= 0 else f"({delta})"
        op = "branch" if self.c else "branchOrTrap"
        lemma = "ite_eq_left" if take else "ite_eq_right"
        proof = f"change some (if {test} then {op} {s} {d} else {self.fall(i)} {s}) = _; rw [{lemma} {hyp}"
        if take:
            proof += f", {'C.' if self.c else ''}taken {s} {hex(self.pc[i])} {d} {dest} rfl rfl"
            if not self.c:
                proof += " rfl"
        return proof + "]"

    def expand(self, text):
        # Expand the proof lines after instantiating width-dependent addresses.
        prefix = "C." if self.c else ""
        text = text.replace("@ISA", prefix).replace("@TICK", f"({prefix}dispatch image.base blocks)")
        text = re.sub(r'@pc(\d+)', lambda m: hex(self.pc[int(m[1])]), text)
        text = re.sub(r'@next(\d+)', lambda m: self.fall(int(m[1])), text)
        text = re.sub(r'@ret (\w+) (\w+)', lambda m:
                      f"exact {prefix}ret_zero {m[1]} " + (f"{self.widths[-1]} " if self.c else "") + m[2], text)
        def edge(m):
            i, t, evidence = int(m[1]), m[2], m[3]
            if evidence.startswith('branch '):
                _, s, choice, hyp, test = evidence.split(' ', 4)
                evidence = self.branch(i, s, test, choice == 'yes', hyp)
            return self.step(i, t, evidence)
        return re.sub(r'@step (\d+) (\w+) (.+)', edge, text)

    def template(self, name):
        return (Path(__file__).parent / "templates" / (name+".lean.in")).read_text().rstrip() + "\n\n"

    def array(self, start):
        if start != 0 or len(self.code) != 12:
            return ""
        ops = [(i.op, i.args) for i in self.code]
        if (ops[0] != ("addi",(12,0,0)) or ops[1] != ("beq",(11,0,self.pc[10]-self.pc[1]))
                or ops[2] not in [("add",(11,10,11)),("add",(11,11,10))]
                or ops[3:10] != [("lbu",(13,10,0)), ("addi",(13,13,1)), ("sb",(10,13,0)),
                    ("andi",(13,13,255)), ("addi",(10,10,1)), ("add",(12,12,13)),
                    ("bne",(10,11,self.pc[3]-self.pc[9]))]
                or ops[10] not in [("addi",(10,12,0)), ("add",(10,0,12))]
                or ops[11] != ("jalr",(0,1,0))):
            return ""
        src = self.template("array")
        if ops[10][0] == "add":
            src = src.replace("addImm (read s 12) 0", "0 + read s 12").replace("add_zero, mask_mask, mask_mask", "Nat.zero_add, mask_mask")
        if ops[2][1][1] == 11:
            src = src.replace("read b 10 + read b 11", "read b 11 + read b 10").replace("rw [hx, hn, mask_mask]", "rw [hx, hn, Nat.add_comm (xs.length+1), mask_mask]")
        return self.expand(src)

    def total(self, src):
        return src.replace("@TOTAL", "change Total (C.machine image) (enter image.entry x y z s) (scalar x y z) s.memory s.events" if self.c else "apply Total.correct")

    def countdown(self, start, alu, pure):
        """Single back edge, one decrement, straight-line body in caller-saved registers."""
        last = len(self.code)-1
        if start or not 4 <= last <= 14:
            return ""
        ops = [(i.op, i.args) for i in self.code]
        if (ops[0] != ("beq", (11,0,self.pc[last]-self.pc[0])) or
                ops[-2:] != [("bne",(11,0,self.pc[1]-self.pc[-2])), ("jalr",(0,1,0))] or
                ops.count(("addi",(11,11,-1))) != 1):
            return ""
        body, update = [], []
        prev = "a"
        env = {0:"0", 10:"x", 12:"z"}
        raw = {0:"0", 10:"(read seed 10)", 12:"(read seed 12)"}
        for i, inst in enumerate(self.code[1:-2],1):
            if inst.op not in pure or inst.op == "sub":
                return ""
            dst = inst.args[0]
            if ops[i] != ("addi",(11,11,-1)):
                if dst not in {5,6,7,10,13,14,15,16,17,28,29,30,31}:
                    return ""
                try:
                    term = alu(inst, env.__getitem__)
                    value = alu(inst, raw.__getitem__)
                except KeyError:
                    return ""
                # Bound the size of the proof term even for repeated squaring.
                if len(value) > 8192:
                    return ""
                env[dst] = f"v{i}"
                raw[dst] = f"(mask (mask ({value})))"
                update.append(f"  let v{i} := mask ({term})")
            rhs = alu(inst, lambda r:f"(read {prev} {r})")
            body.extend([f"    let b{i} := @next{i} (write {prev} {dst} ({rhs}))",
                         f"    @step {i} b{i} rfl"])
            prev = f"b{i}"
        if env[10] == "x":
            return ""
        # Avoid generating unused local definitions for dead writes.
        needed = {env[10]}
        retained = []
        for line in reversed(update):
            if line.split()[1] in needed:
                retained.append(line)
                needed.update(re.findall(r'\b(?:v\d+|x|z)\b', line))
        if "x" not in needed:
            return ""
        src = self.total(self.template("countdown"))
        for key, value in [("LAST",str(last)),("BACK",str(last-1)),("@END",prev),
                           ("@BODY","\n".join(body)),("@RAW",raw[10]),
                           ("@UPDATE","\n".join(list(reversed(retained))+["  "+env[10]])),
                           ("@Z","z" if "z" in needed else "_z")]:
            src = src.replace(key, value)
        return self.expand(src)

    def nested(self, start):
        if start or len(self.code) != 18:
            return ""
        ops = [(i.op,i.args) for i in self.code]
        one, tmp = self.code[1].args[0], self.code[9].args[0]
        if {one,tmp} != {13,16}:
            return ""
        pc = self.pc
        if ops != [
            ("beq",(11,0,pc[17]-pc[0])), ("addi",(one,0,1)), ("jal",(0,pc[6]-pc[2])),
            ("xor",(10,10,11)), ("addi",(11,11,-1)), ("beq",(11,0,pc[17]-pc[5])),
            ("beq",(12,0,pc[3]-pc[6])), ("addi",(15,0,0)), ("addi",(14,0,1)),
            ("mul",(tmp,10,10)), ("add",(10,15,tmp)), ("addi",(14,14,-1)),
            ("add",(17,12,14)), ("addi",(15,15,1)), ("bne",(17,one,pc[9]-pc[14])),
            ("sub",(10,tmp,14)), ("jal",(0,pc[3]-pc[16])), ("jalr",(0,1,0))]:
            return ""
        src = self.total(self.template("nested"))
        for i, state in [(2,"c"), (16,"h")]:
            op = f"C.jumpTo {state} {self.widths[i]}" if self.c else f"jump {state}"
            delta = self.code[i].args[-1]
            proof = (f"change {op} 0 (unsigned (Int.ofNat {state}.pc + ({delta}))) = _; "
                     f"rw [show {state}.pc = {hex(pc[i])} from rfl]; rfl")
            src = src.replace(f"@jump{i} {state}", proof)
        sub = f"sub_step g 10 (read g {tmp}) (read g 14)"
        if self.c:
            sub = f"congrArg (C.data {self.widths[15]} g) ({sub})"
        src = src.replace("@SUB", "exact "+sub)
        return self.expand(src.replace("ONE", str(one)).replace("TMP", str(tmp)))

    def call(self, start, alu):
        if start != 2 or len(self.code) != 9:
            return ""
        ops = [(i.op,i.args) for i in self.code]
        if ops[0][0] not in {"mul","xor","and","or","add"} or ops[0][1] != (10,10,10):
            return ""
        if ops[1:] != [("jalr",(0,1,0)), ("addi",(2,2,-16)), ("sw",(2,1,12)),
                        ("jal",(1,self.pc[0]-self.pc[4])), ("addi",(10,10,1)),
                        ("lw",(1,2,12)), ("addi",(2,2,16)), ("jalr",(0,1,0))]:
            return ""
        src = self.template("call")
        for key, operand in [("@LEAF","x"),("@RAW","(read d 10)"),("@INPUT","(mask x)")]:
            src = src.replace(key, alu(self.code[0], lambda _:operand))
        def drive(m):
            i, t = int(m[1]), m[2]
            jump = lambda s: f"C.jumpTo {s} {self.widths[i]}" if self.c else f"jump {s}"
            data = lambda s, x: f"C.data {self.widths[i]} {s} ({x})" if self.c else x
            if i == 3:
                term = data("b", "storeResult b (addr b 2 12) 4 (read b 1)")
                proof = (f"change {term} = _; rw [show addr b 2 12 = 12 from rfl, "
                         "show read b 1 = 0 from rfl]; unfold storeResult; rw [spill b s.memory rfl]; rfl")
            elif i == 4:
                proof = (f"change {jump('c')} 1 (unsigned (Int.ofNat c.pc + ({self.code[i].args[-1]}))) = _; "
                         f"rw [show c.pc = {hex(self.pc[4])} from rfl]; rfl")
            elif i == 1:
                proof = (f"change {jump('e')} 0 (addr e 1 0 &&& 0xfffffffe) = _; "
                         f"unfold addr; rw [show read e 1 = {hex(self.pc[5])} from rfl]; rfl")
            elif i == 6:
                term = data("g", "loadResult g (addr g 2 12) 4 (fun v => next (write g 1 v))")
                proof = (f"change {term} = _; rw [show addr g 2 12 = 12 from rfl]; unfold loadResult; "
                         "rw [reload g s.memory rfl]; rfl")
            elif i == 8:
                proof = f"exact C.ret_zero i {self.widths[i]} rfl" if self.c else "exact ret_zero i rfl"
            else:
                proof = "rfl"
            return f"rw [{self.advance(i,t,proof)}]"
        return self.expand(re.sub(r"@drive (\d+) (\w+)", drive, src))
