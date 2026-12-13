import RV2Lean.Protocol

/-! Infinite interleavings after one start. An input event is an atomic delivery
or loss. Retries can be arbitrarily far apart. No timing bound is assumed. -/
namespace RV2Lean.Protocol

abbrev Schedule := Nat → Message

def history (e : Schedule) (n : Nat) := (List.range n).map e

def atTime (e : Schedule) (n : Nat) := run initial (.start :: history e n)

theorem successor (e : Schedule) (n : Nat) :
    atTime e (n+1) = deliver (atTime e n) (e n) := by
  simp [atTime,history,run,List.range_succ]

theorem decision_forever (e : Schedule) (n : Nat) (b : Bool)
    (h : (atTime e n).coord.decision = some b) (m : Nat) (later : n ≤ m) :
    (atTime e m).coord.decision = some b := by
  induction later with
  | refl => exact h
  | @step k _ ih => rw [successor]; exact stable _ _ _ ih

theorem report_forever (e : Schedule) (n : Nat) (i : Peer) (b : Bool)
    (h : (atTime e n).reported i = some b) (m : Nat) (later : n ≤ m) :
    (atTime e m).reported i = some b := by
  induction later with
  | refl => exact h
  | @step k _ ih =>
    have decided := (safety (.start :: history e k)).2 i b ih
    rw [successor]
    cases e k with
    | notify j =>
      simp only [deliver]
      split
      · exact decided
      · exact ih
    | _ => exact ih

/-- Agreement even if the two observations are made at different times. -/
theorem across_time (e : Schedule) (n m : Nat) (i j : Peer) (a b : Bool)
    (hi : (atTime e n).reported i = some a)
    (hj : (atTime e m).reported j = some b) : a = b :=
  agreement (.start :: history e (max n m)) i j a b
    (report_forever e n i a hi _ (Nat.le_max_left n m))
    (report_forever e m j b hj _ (Nat.le_max_right n m))

private theorem common_time (P : Peer → Nat → Prop)
    (eventual : ∀ i, ∃ k, ∀ n ≥ k, P i n) :
    ∃ k, ∀ n ≥ k, ∀ i, P i n := by
  obtain ⟨p,hp⟩ := eventual .P
  obtain ⟨q,hq⟩ := eventual .Q
  obtain ⟨r,hr⟩ := eventual .R
  refine ⟨max p (max q r), ?_⟩
  intro n hn i
  cases i
  · exact hp n (by omega)
  · exact hq n (by omega)
  · exact hr n (by omega)

def VotesArrive (e : Schedule) := ∀ i, ∃ t b, e t = .vote i b

def NotificationsRecur (e : Schedule) :=
  ∀ i t, ∃ k ≥ t, e k = .notify i

/-- The coordinator needs one delivered vote per peer. -/
theorem eventually_decides (e : Schedule) (votes : VotesArrive e) :
    ∃ n b, (atTime e n).coord.decision = some b := by
  have delivered (i : Peer) : ∃ k, ∀ n ≥ k, Includes i (history e n) := by
    obtain ⟨t,b,hb⟩ := votes i
    refine ⟨t+1, fun n hn => ⟨b,?_⟩⟩
    exact List.mem_map.mpr ⟨t,List.mem_range.mpr hn,hb⟩
  obtain ⟨k,hk⟩ := common_time (fun i n => Includes i (history e n)) delivered
  exact ⟨k,progress_after_start _ (hk k (Nat.le_refl k))⟩

/-- Fair delivery yields a permanently shared decision, despite unbounded
    losses and arbitrary ordering, duplicates and conflicting retries. -/
theorem convergence (e : Schedule) (votes : VotesArrive e)
    (notifications : NotificationsRecur e) :
    ∃ n b, ∀ m ≥ n, (atTime e m).coord.decision = some b ∧
      ∀ i, (atTime e m).reported i = some b := by
  obtain ⟨k,b,decided⟩ := eventually_decides e votes
  have eventually (i : Peer) : ∃ t, ∀ m ≥ t, (atTime e m).reported i = some b := by
    obtain ⟨t,after,notified⟩ := notifications i k
    have recv : (atTime e (t+1)).reported i = some b := by
      rw [successor,notified]
      simp only [deliver,ite_true]
      exact decision_forever e k b decided t after
    exact ⟨t+1,report_forever e _ i b recv⟩
  obtain ⟨n,hn⟩ := common_time (fun i m => (atTime e m).reported i = some b) eventually
  exact ⟨max n k,b,fun m hm => ⟨decision_forever e k b decided m (by omega),hn m (by omega)⟩⟩

theorem permanent_loss (n : Nat) : (atTime (fun _ => .loss) n).coord.decision = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [successor]; exact ih

end RV2Lean.Protocol
