import Cleap.Bridge.M51Retire

/-!
# Cleap.Bridge.M130Seed: a bounded search that starts with one more fact (step M130)

doc/TASK-LEAN-AFTER-1017.md M130; doc/reports/REPORT-M130.md. Step M51's search starts with the guards as its active facts. Here it starts with one more, which follows from them. Such a
start is as sound as the other one, and never says the opposite. But it can lose the answer, since the fact takes a slot, or is evicted, or evicts another one.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab lowest cuts start pruned accept push implied)
open Cleap.Bridge.M41Pair (Direction directions)
open Cleap.Bridge.M51Retire

namespace Cleap.Bridge.M130Seed

variable {lim : Limits} {n : Nat} {gs : List Con}

/-! ## The start -/

/-- **One more fact, with its evidence**: lines that step M23's check accepts, and one of them, or a sign of an unknown. A guard is no seed. -/
structure Seed (n : Nat) (gs : List Con) where
  lines : List Line
  src : Src
  row : Row
  checked : Checked n gs lines
  found : M23Round.find n gs lines lines.length src = .ok row
  new : derived src = true

/-- Why lines and a source are no seed. -/
inductive Unfit where
  | refused (why : Refused)
  | last (why : Why)
  /-- The source is a guard, which is active already. -/
  | guard
  deriving DecidableEq, Repr

/-- **The only way from data to a seed.** -/
def Seed.make (n : Nat) (gs : List Con) (lines : List Line) (src : Src) : Except Unfit (Seed n gs) :=
  match hc : firstWrong n gs lines 0 lines with
  | some why => .error (.refused why)
  | none => match hf : M23Round.find n gs lines lines.length src with
    | .error why => .error (.last why)
    | .ok row => if hd : derived src = true then .ok ⟨lines, src, row, hc, hf, hd⟩ else .error .guard

/-- The state with the guards and the seed. The seed is the last fact, and can be evicted like any derived one. -/
def seeded (s : Seed n gs) : State :=
  { lines := s.lines, facts := (initial gs).facts ++ [⟨s.src, s.row, 0⟩], clock := 1, peak := gs.length + 1 }

theorem initial_length : (initial gs).facts.length = gs.length := by
  show (gs.zipIdx.map _).length = _
  rw [List.length_map, List.length_zipIdx]

theorem seeded_length (s : Seed n gs) : (seeded s).facts.length = gs.length + 1 := by
  show ((initial gs).facts ++ _).length = _
  rw [List.length_append, initial_length]; rfl

/-! ## A seed is as sound as no seed -/

/-- **The evidence of a seeded start is in order.** -/
theorem seeded_good (hw : ∀ c ∈ gs, c.cs.length = n) (s : Seed n gs) : Good n gs (seeded s) := ⟨s.checked, fun f hf => by
  rcases List.mem_append.mp hf with hf | hf
  · have := find_grown (more := s.lines) (Nat.zero_le s.lines.length) ((initial_good hw).live f hf)
    rwa [show (initial gs).lines = [] from rfl, List.nil_append] at this
  · cases List.mem_singleton.mp hf; exact s.found⟩

/-- **The evidence stays in order through the whole search**: the check accepts every line at the end, and finds every active fact there. -/
theorem seeded_replays (hw : ∀ c ∈ gs, c.cs.length = n) (s : Seed n gs) (k fuel : Nat) :
    Good n gs (rounds lim n gs k fuel (seeded s)).last := rounds_good (seeded_good hw s)

/-- **The seed's own lines are never lost**, also where the seed is evicted. -/
theorem seeded_grows (hw : ∀ c ∈ gs, c.cs.length = n) (s : Seed n gs) (k fuel : Nat) :
    ∃ more, (rounds lim n gs k fuel (seeded s)).last.lines = s.lines ++ more := rounds_grows (seeded_good hw s)

/-- **A seed changes no solution**: with it, the active facts have the same solutions as the guards alone. -/
theorem seeded_iff (hw : ∀ c ∈ gs, c.cs.length = n) (s : Seed n gs) {y : List Nat} :
    (∀ f ∈ (seeded s).facts, Holds n y f.row) ↔ ∀ f ∈ (initial gs).facts, Holds n y f.row :=
  ⟨fun h f hf => h f (List.mem_append_left _ hf), fun h f hf => ((seeded_good hw s).holds (fun c hc => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hc
    have := h ⟨.row i, (c.cs, c.k), 0⟩ (List.mem_map.mpr ⟨(c, i), List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, e]), rfl⟩)
    exact decide_eq_true this.2)).1 f hf⟩

/-! ## Two replies to one question -/

/-- What became of a reply when the start changed. -/
inductive Change where
  /-- The same derivation or numbers. -/
  | same
  /-- **Changed evidence**: the same answer, with another derivation or other numbers. -/
  | evidence
  /-- **A lost reply**: there was an answer, and now the search stops without one. -/
  | lost
  | gained
  /-- Both stop without an answer. -/
  | neither
  deriving DecidableEq, Repr

/-- There is an answer, "no solution" or a solution. -/
def answered : Found n gs → Bool
  | .replied (.excluded ..) | .replied (.point ..) => true
  | _ => false

/-- **The comparison.** It needs no case for "no solution" against a solution: the proofs in the two replies contradict each other. -/
def compare : Found n gs → Found n gs → Change
  | .replied (.excluded D _), .replied (.excluded E _) => if D = E then .same else .evidence
  | .replied (.point y _ _), .replied (.point z _ _) => if y = z then .same else .evidence
  | .replied (.excluded _ h), .replied (.point _ _ hy) => absurd hy (check_sound h)
  | .replied (.point _ _ hy), .replied (.excluded _ h) => absurd hy (check_sound h)
  | a, b => if answered a then .lost else if answered b then .gained else .neither

theorem open_iff (x y : Bool) (h : ¬(x = true ∧ y = true)) : let c := if x then Change.lost else if y then .gained else .neither
    ((c = .same ∨ c = .evidence) ↔ x = true ∧ y = true) ∧ (c = .lost ↔ x = true ∧ y = false) ∧ (c = .gained ↔ x = false ∧ y = true) := by
  revert h; cases x <;> cases y <;> decide

/-- **`compare` says what became of the answer.** -/
theorem compare_iff (a b : Found n gs) :
    ((compare a b = .same ∨ compare a b = .evidence) ↔ answered a = true ∧ answered b = true) ∧
    (compare a b = .lost ↔ answered a = true ∧ answered b = false) ∧
    (compare a b = .gained ↔ answered a = false ∧ answered b = true) := by
  rcases a with (⟨D, h⟩ | ⟨y, l, h⟩ | w) | _ <;> rcases b with (⟨E, h'⟩ | ⟨z, l', h'⟩ | w') | _ <;>
    first
    | exact absurd h' (check_sound h)
    | exact absurd h (check_sound h')
    | (dsimp only [compare, answered]; split <;> decide)
    | exact open_iff _ _ (by dsimp only [answered]; decide)

/-! ## Slots -/

/-- **The slots that are left** for new facts. -/
def slots (lim : Limits) (st : State) : Nat := lim.facts - st.facts.length

/-- **A seed costs one slot**, whatever it says. With a limit that is one higher it costs none. This is the comparison that tells a lost slot from everything else. -/
theorem slots_seeded (s : Seed n gs) :
    slots lim (seeded s) = slots lim (initial gs) - 1 ∧ slots { lim with facts := lim.facts + 1 } (seeded s) = slots lim (initial gs) := by
  unfold slots
  rw [seeded_length, initial_length]
  exact ⟨(Nat.sub_sub ..).symm, Nat.add_sub_add_right ..⟩

/-- Without a slot, and without retiring, a new fact finds no place. -/
theorem add_full (hd : lim.dominance = false) (he : lim.evict = false) {st : State} (hf : lim.facts ≤ st.facts.length) (ps : List (Int × Src)) (d : Row → Nat) :
    st.add lim n gs ps d = st ∨ st.add lim n gs ps d = { st with full := true } := by
  unfold State.add
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · rw [hd]
      dsimp only
      have : M51Retire.room lim (if false = true then undominated ‹Row› st.facts else st.facts) = none := by
        unfold M51Retire.room
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right (Nat.not_lt.mpr hf), he]; rfl
      rw [this]
      exact .inr rfl

/-- What stays when no slot is left. -/
structure Stuck (lim : Limits) (st s : State) : Prop where
  added : s.added = st.added
  lines : s.lines = st.lines
  facts : s.facts.map Fact.pair = st.facts.map Fact.pair
  full : lim.facts ≤ s.facts.length

theorem touch_pairs (st : State) (ps : List (Int × Src)) : (st.touch ps).facts.map Fact.pair = st.facts.map Fact.pair := by
  show (st.facts.map _).map _ = _
  rw [List.map_map]
  refine List.map_congr_left fun f _ => ?_
  show Fact.pair (if _ then _ else _) = _
  split <;> rfl

theorem stuck_kept (hd : lim.dominance = false) (he : lim.evict = false) (st : State) : Kept lim n gs (Stuck lim st) where
  touch s ps h := ⟨h.added, h.lines, (touch_pairs s ps).trans h.facts, by show _ ≤ (s.facts.map _).length; rw [List.length_map]; exact h.full⟩
  add s ps d h := by
    rcases add_full (n := n) (gs := gs) hd he h.full ps d with e | e <;> rw [e]
    · exact h
    · exact ⟨h.added, h.lines, h.facts, h.full⟩

/-- **Without a slot the search is one round.** No fact comes, no line, and a second round never starts: what the first simplex problem doesn't settle stays open. -/
theorem one_round (hd : lim.dominance = false) (he : lim.evict = false) {st : State} (hf : lim.facts ≤ st.facts.length) (k fuel : Nat) :
    (rounds lim n gs (k + 1) fuel st).rounds = k + 1 ∧ Stuck lim st (rounds lim n gs (k + 1) fuel st).last := by
  have H := stuck_kept (n := n) (gs := gs) hd he st
  refine ⟨?_, rounds_keeps H _ _ _ ⟨rfl, rfl, rfl, hf⟩⟩
  unfold rounds
  split
  · rfl
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i e
        have h1 := (congrArg (fun x => Stuck lim st x.2.2) e).mp (bounds_keeps H _ _ _ _ ⟨rfl, rfl, rfl, hf⟩)
        split
        · rfl
        · rename_i e
          have h2 := (congrArg (fun x => Stuck lim st x.2.2) e).mp (sums_keeps H _ _ _ _ h1)
          have h3 := cuts_keeps H (cuts (st.facts.map Fact.pair)) _ h2
          dsimp only
          rw [ite_eq_left h3.added]

/-- **A seed in the last slot** leaves the search one round. -/
theorem seed_in_last_slot (hd : lim.dominance = false) (he : lim.evict = false) (s : Seed n gs) (hf : lim.facts ≤ gs.length + 1) (k fuel : Nat) :
    (rounds lim n gs (k + 1) fuel (seeded s)).rounds = k + 1 :=
  (one_round hd he (by rw [seeded_length]; exact hf) k fuel).1

end Cleap.Bridge.M130Seed
