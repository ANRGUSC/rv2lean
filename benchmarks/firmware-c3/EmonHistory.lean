import EmonEntry

/-!
Two serialized observations. The earlier one is increasing with no retries
outstanding. The only relation required between the two dispatches is that
the counter word survives from the actual linked store to the next entry.
-/
namespace EmonHistory
open RV2Lean Machine.RiscV EmonRestartCPU EmonRestartDigits EmonRestartCall
open EmonRestartScan EmonRestartLedger EmonRestartReturn EmonRestartPrefix
open EmonRestartReading EmonTimer EmonEntry
open EmonBinary (obj sp uart)
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

theorem commit {m b a old} (h : Compared m b a old)
    (increase : old < a) (fits : a < modulus)
    (quiet : C3.load b (m.obj+25) 1 = some 0)
    (mapped : C3.mapped b (m.obj+28) 4 true = true)
    (ram : m.obj + 32 < 0x60000000) :
    ∃ c, Path b c ∧ Point c 0x4201105e ∧ C3.load c (m.obj+28) 4 = some a := by
  let t := atPC b 0x42011072
  let u := get t 15 0 (m.obj+25) 1 0x42011076
  let v := atPC u 0x4201105c
  let c := put v (m.obj+28) 4 a 0x4201105e
  have dec := EmonBinary.restartDecision b old a h.point.site h.point.ready h.previous h.counter
  rw [ite_eq_right (Nat.not_le.mpr increase)] at dec
  have p : Path b t := .one .check dec
  have ob : read t.cpu 8 = m.obj := h.obj
  have q : Path t u := go (b:=t) (pc:=0x42011072) ⟨rfl,h.point.ready⟩ .retry 4 (.lbu 15 8 25)
    (by decide +kernel) (by decide +kernel)
    (loadOne (shiftAddr ob (by omega) (by omega) (by omega)) quiet rfl)
  have r : Path u v := go (b:=u) (pc:=0x42011076) ⟨rfl,h.point.ready⟩ .retry 2 (.beq 15 0 (-26))
    (by decide +kernel) (by decide +kernel) rfl
  have ov : read v.cpu 8 = m.obj := h.obj
  have store : Path v c := go (b:=v) (pc:=0x4201105c) ⟨rfl,h.point.ready⟩ .check 2 (.sw 8 9 28)
    (by decide +kernel) (by decide +kernel)
    (storeFour (shiftAddr ov (by omega) (by omega) (by omega)) h.counter (by omega) mapped rfl)
  exact ⟨c,.seq p (.seq q (.seq r store)),⟨rfl,h.point.ready⟩,word (b:=v) mapped fits⟩

abbrev observation (json : Bool) (bs : List Nat) (ram other) :=
  caller json (width json + bs.length) ram other

/-- Execute the previous observation, starting with any smaller stored
counter, including zero. The retry byte is checked in the caller's RAM. -/
theorem first {json : Bool} {ram other old} (bs : List Nat)
    (fits : width json + bs.length ≤ 1024)
    (input : Bytes (observation json bs ram other) (line + width json) bs)
    (initial : C3.load (observation json bs ram other) (obj+28) 4 = some old)
    (increase : old < decimal (digits bs))
    (quiet : C3.load (observation json bs ram other) (obj+25) 1 = some 0)
    (mem : Memory (observation json bs ram other) Checked.bottom obj uart) :
    ∃ c, Path (observation json bs ram other) c ∧ Point c 0x4201105e ∧
      C3.load c (obj+28) 4 = some (decimal (digits bs)) := by
  let m := lineLayout json bs fits
  obtain ⟨b,entry,h,seen,prev,mb,retry⟩ :=
    prepared (m:=m) (json:=json) (ram:=ram) (other:=other) (n:=width json + bs.length)
      bs rfl rfl rfl rfl rfl input initial (by omega) mem
  have extent : m.src+bs.length = m.limit := rfl
  have space : m.src ≤ m.limit := by omega
  obtain ⟨t,p,f,ht⟩ := setup h space
  obtain ⟨x,q,g,hx⟩ := beginLoop ht space
  have bytes := sameBytes (f.trans g) (Nat.le_refl _) (Nat.le_of_eq extent) seen
  obtain ⟨y,v,j,pc,hy⟩ := scan bs hx bytes extent (by decide) (by decide)
  have all := (f.trans g).trans j
  have sep := m.apart
  have oldLoad := (all.outside (m.obj+28) 4 (by omega)).trans prev
  have nonempty : 0 < 0+(takeDigits (9-0) bs).length := by
    change 0 < 0+(digits bs).length
    cases hds : digits bs with
    | nil => simp [decimal,hds] at increase
    | cons x xs => simp
  have limit : decimal (digits bs) < modulus := parsed_counter_fits_u32 bs
  obtain ⟨z,w,l,hz⟩ := reloadCount hy pc nonempty oldLoad (Nat.lt_trans increase limit) limit
  have frame := all.trans l
  have quiet' : C3.load z (m.obj+25) 1 = some 0 :=
    (frame.outside _ _ (by omega)).trans (retry.trans quiet)
  have mapped : C3.mapped z (m.obj+28) 4 true = true := by
    simp only [C3.mapped,frame.regions]
    exact mb.previous
  obtain ⟨c,s,point,value⟩ := commit hz increase limit quiet' mapped (by
    change obj+32 < 0x60000000
    decide +kernel)
  exact ⟨c,.seq entry (.seq p (.seq q (.seq v (.seq w s)))),point,value⟩

/-- Start from a zero counter. Either prefix can be used independently
for each reading. No previous decimal value is supplied at second entry. -/
theorem serialized {json : Bool} {ram other} (env : ABI) (prior : List Nat)
    (fits : width json + prior.length ≤ 1024)
    (input : Bytes (observation json prior ram other) (line + width json) prior)
    (zero : C3.load (observation json prior ram other) (obj+28) 4 = some 0)
    (positive : 0 < decimal (digits prior))
    (quiet : C3.load (observation json prior ram other) (obj+25) 1 = some 0)
    (mem : Memory (observation json prior ram other) Checked.bottom obj uart) :
    ∃ c, Path (observation json prior ram other) c ∧ Point c 0x4201105e ∧
      C3.load c (obj+28) 4 = some (decimal (digits prior)) ∧
      ∀ j bs r o (size : width j + List.length bs ≤ 1024),
        Bytes (observation j bs r o) (line + width j) bs →
        C3.load (observation j bs r o) (obj+28) 4 = C3.load c (obj+28) 4 →
        0 < decimal (digits bs) → decimal (digits bs) ≤ decimal (digits prior) →
        Memory (observation j bs r o) Checked.bottom obj uart →
        Refresh env (lineLayout j bs size) (observation j bs r o) uart (decimal (digits bs)) := by
  obtain ⟨c,p,site,store⟩ := first prior fits input zero positive quiet mem
  refine ⟨c,p,site,store,?_⟩
  intro j bs r o size bytes survives pos restart memory
  exact supportedObservation (json:=j) (ram:=r) (other:=o) env prior bs size bytes
    (survives.trans store) pos restart memory

#print axioms first
#print axioms serialized
end EmonHistory
