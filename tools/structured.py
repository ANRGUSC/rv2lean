"""Generate induction proofs from instruction shapes. A shape match is never evidence."""
from pathlib import Path
import re

class Layout:
    def __init__(self, base, program, offsets=None, widths=None, start=0):
        self.c = offsets is not None
        self.code = program
        self.pc = [base+i for i in offsets] if self.c else [base+4*i for i in range(len(program))]
        self.widths = widths or [4]*len(program)
        from cfg import CFG
        self.graph = CFG(program,self.pc,start)

    def fall(self, i):
        return f"C.fall {self.widths[i]}" if self.c else "next"

    def advance(self, i, t, proof):
        addr = hex(self.pc[i])
        if self.c:
            advance = f"C.advance {addr} {t} rfl rfl (by decide) (by {proof}) (by decide)"
        else:
            advance = f"advance {addr} {i} {t} rfl rfl (by decide) (by rfl) (by {proof})"
        return advance

    def step(self, i, t, proof="rfl", frame="rfl"):
        advance = self.advance(i, t, proof)
        return f"refine onward {t} (fun _ => {advance}) {frame} ?_"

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
            frame = "rfl"
            if evidence.startswith("volatile "):
                _,prev,reg,evidence=evidence.split(" ",3)
                frame=f"(volatile_write {prev} {reg} _ (by decide))"
            if evidence.startswith("memory "):
                frame="(frame_regs _ _ rfl)"
                evidence=evidence[7:]
            return self.step(i, t, evidence,frame)
        return re.sub(r'@step (\d+) (\w+) (.+)', edge, text)

    def template(self, name):
        return (Path(__file__).parent / "templates" / (name+".lean.in")).read_text().rstrip() + "\n\n"

    def array(self, start):
        from slices import recover
        return recover(self,start)

    def total(self, src):
        return src.replace("@TOTAL", "change Total (C.machine image) (enter image.entry x y z s) (scalar x y z) s.memory s.events" if self.c else "apply Total.correct")

    def countdown(self, start, alu, pure):
        """Single back edge, one decrement, straight-line body in caller-saved registers."""
        last = len(self.code)-1
        if start or not 4 <= last <= 14:
            return ""
        ops = [(i.op, i.args) for i in self.code]
        if len(self.graph.loops)!=1 or ops[-1]!=("jalr",(0,1,0)):
            return ""
        loop=self.graph.loops[0]
        if (loop.head not in (1,3) or loop.latch!=last-1 or loop.exits!={last} or
            self.code[loop.latch].op!="bne"):
            return ""
        counter,limit,_=self.code[loop.latch].args
        temps={5,6,7,13,14,15,16,17,28,29,30,31}
        sentinel=loop.head==3
        if sentinel:
            if (len({counter,limit}&temps)!=2 or ops[0]!=("addi",(counter,11,-1)) or
                ops[2]!=("addi",(limit,0,-1))):
                return ""
        elif (counter,limit)!=(11,0):
            return ""
        guard=1 if sentinel else 0
        decrement=("addi",(counter,counter,-1))
        if (ops[guard]!=("beq",(11,0,self.pc[last]-self.pc[guard])) or
            ops[loop.head:-2].count(decrement)!=1): return ""
        body, update = [], []
        prev = "a"
        env = {0:"0", 10:"x", 12:"z"}
        raw = {0:"0", 10:"(read seed 10)", 12:"(read seed 12)"}
        for i, inst in enumerate(self.code[loop.head:-2],loop.head):
            if inst.op not in pure or inst.op == "sub":
                return ""
            dst = inst.args[0]
            if ops[i] != decrement:
                if dst not in (temps | {10}) - {counter,limit}:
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
        src = self.total(self.template("sentinel" if sentinel else "countdown"))
        src = src.replace("@CNT",str(counter)).replace("@LIMIT",str(limit))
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
