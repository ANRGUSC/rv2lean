import RV2Lean.Ops
open Machine.RiscV

namespace RV2Lean

def repeatWord (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => repeatWord f (mask (f x)) n

/-- A counted loop with an arbitrary pure word update. -/
def counted (f : Nat → Nat) : Plan := [
  fun s => some (if read s 11 = read s 0 then branchOrTrap s 16 else next s),
  fun s => setReg s 11 (addImm (read s 11) (-1)),
  fun s => setReg s 10 (f (read s 10)),
  fun s => some (if read s 11 ≠ read s 0 then branchOrTrap s (-8) else next s),
  fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem before {rom : Image} {p : Plan} {s : State} {v : Nat} (h : Valid rom p)
    (pc i : Nat) (t : State)
    (ha : (s.halted || s.trap.isSome) = false)
    (hp : s.pc = pc) (hne : pc ≠ 0)
    (hi : index rom.base pc = some i)
    (he : (p[i]?).bind (fun a => a s) = some t)
    (hf : frame t = frame s) (hm : t.memory = s.memory) (hv : t.events = s.events)
    (post : Correct rom t v) : Correct rom s v := by
  obtain ⟨u, path, val, fr, mem, ev⟩ := post
  have hs : machine rom s = some t := by
    rw [specialize h]
    unfold dispatch
    rw [hp, hi]
    exact he
  exact ⟨u, .step ha (hp ▸ hne) hs path, val, fr.trans hf, mem.trans hm, ev.trans hv⟩

private theorem loopReturn {rom : Image} {f : Nat → Nat} (h : Valid rom (counted f))
    (hb : rom.base = 0x80010000)
    (s : State) (ha : (s.halted || s.trap.isSome) = false)
    (hp : s.pc = 0x80010010) (hr : read s 1 = 0) :
    Correct rom s (read s 10) := by
  refine before h 0x80010010 4 {s with pc := 0} ha hp (by decide) (by rw [hb]; rfl)
    (ret_zero s hr) rfl rfl rfl ?_
  exact ⟨_, .here _ ha rfl, rfl, rfl, rfl, rfl⟩

private theorem body {rom : Image} {f : Nat → Nat} (h : Valid rom (counted f))
    (hb : rom.base = 0x80010000) (n : Nat) (s : State)
    (ha : (s.halted || s.trap.isSome) = false) (hp : s.pc = 0x80010004)
    (hr : read s 1 = 0) (hn : read s 11 = n+1) (lt : n+1 < modulus) :
    Correct rom s (repeatWord f (read s 10) (n+1)) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    let a := next (write s 11 (addImm (read s 11) (-1)))
    let b := next (write a 10 (f (read s 10)))
    refine before h 0x80010004 1 a ha hp (by decide) (by rw [hb]; rfl) rfl rfl rfl rfl ?_
    have pa : a.pc = 0x80010008 := by change mask (s.pc + 4) = _; rw [hp]; rfl
    refine before h 0x80010008 2 b ha pa (by decide) (by rw [hb]; rfl) rfl rfl rfl rfl ?_
    have pb : b.pc = 0x8001000c := by change mask (a.pc + 4) = _; rw [pa]; rfl
    have dec : read b 11 = n := by
      change mask (mask (addImm (read s 11) (-1))) = n
      rw [mask_mask, hn, decrement lt]
      exact Nat.mod_eq_of_lt (by omega)
    have sq : read b 10 = mask (f (read s 10)) := mask_mask _
    rw [repeatWord, ← sq]
    cases n with
    | zero =>
      refine before h 0x8001000c 3 (next b) ha pb (by decide) (by rw [hb]; rfl) ?_ rfl rfl rfl ?_
      · change some (if read b 11 ≠ 0 then branchOrTrap b (-8) else next b) = _
        rw [dec, ite_eq_right (by decide : ¬ (0 : Nat) ≠ 0)]
      · apply loopReturn h hb (next b) ha _ hr
        change mask (b.pc + 4) = _
        rw [pb]
        rfl
    | succ k =>
      let c := {b with pc := 0x80010004}
      refine before h 0x8001000c 3 c ha pb (by decide) (by rw [hb]; rfl) ?_ rfl rfl rfl ?_
      · change some (if read b 11 ≠ 0 then branchOrTrap b (-8) else next b) = _
        rw [dec, ite_eq_left (Nat.succ_ne_zero _), taken b _ (-8) 0x80010004 pb rfl rfl]
      · exact ih k (by omega) c ha rfl hr dec (by omega)

/-- Countdown proof by a decreasing natural counter, including the zero case. -/
theorem counted_correct {rom : Image} {f : Nat → Nat} (h : Valid rom (counted f))
    (hb : rom.base = 0x80010000) (he : rom.entry = rom.base)
    (x y z : Nat) (initial : State) :
    Correct rom (enter rom.entry x y z initial) (repeatWord f (mask x) (mask y)) := by
  let s := enter rom.entry x y z initial
  have hp : s.pc = 0x80010000 := he.trans hb
  have bound : mask y < modulus := Nat.mod_lt _ (by decide)
  cases hy : mask y with
  | zero =>
    let t := {s with pc := 0x80010010}
    refine before h 0x80010000 0 t rfl hp (by decide) (by rw [hb]; rfl) ?_ rfl rfl rfl ?_
    · change some (if mask y = 0 then branchOrTrap s 16 else next s) = _
      rw [ite_eq_left hy, taken s _ 16 0x80010010 hp rfl rfl]
    · exact loopReturn h hb t rfl rfl rfl
  | succ n =>
    refine before h 0x80010000 0 (next s) rfl hp (by decide) (by rw [hb]; rfl) ?_ rfl rfl rfl ?_
    · change some (if mask y = 0 then branchOrTrap s 16 else next s) = _
      rw [hy, ite_eq_right (Nat.succ_ne_zero _)]
    · have pn : (next s).pc = 0x80010004 := by change mask (s.pc+4) = _; rw [hp]; rfl
      exact body h hb n (next s) rfl pn rfl hy (hy ▸ bound)

end RV2Lean
