import Cleap.Bridge.REP5Consumer
library_module bridge

/-!
# Cleap.Bridge.REP5Basis: the finite basis for shared and repeated use (step REP5.3)

doc/TASK-REP5.md; doc/DESIGN.md D24, D33, Q22. `tested_iff` quantifies over sequences of positions. This module
makes the basis a list (`tests`), and joins it with the first grammar.

* `tests a`: every sequence of bits of the type, without repetitions and not empty. `tests_iff` is the theorem with
  this list.
* `agree_shared`: a consumer of the first grammar is a client that uses the shared value once.
* **`bits_iff`**: for a pair of bits the first basis (the whole pair and both projections) needs exactly one test more
  when the value is shared: **both bits, the second first**. None of the four can be left out
  (`Cleap/Tests/REP5Independent.lean`).
* `agree_of_bound`: agreement at every list of alternatives, from the lists up to a length at which each run ends.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## The tests, as a list -/

/-- All bits of a type, from left to right. -/
def Leaf.all : (a : Ty) → List (Leaf a)
  | .bit => [.bit]
  | .pair a b => (Leaf.all a).map .fst ++ (Leaf.all b).map .snd

theorem Leaf.mem_all : ∀ {a : Ty} (l : Leaf a), l ∈ Leaf.all a
  | _, .bit => List.mem_cons_self
  | _, .fst l => List.mem_append_left _ (List.mem_map.mpr ⟨l, l.mem_all, rfl⟩)
  | _, .snd l => List.mem_append_right _ (List.mem_map.mpr ⟨l, l.mem_all, rfl⟩)

/-- The sequences over `xs` without repetitions, with at most `n` members. -/
def seqs {α : Type} [DecidableEq α] (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: xs.flatMap fun x => ((seqs xs n).filter fun l => !decide (x ∈ l)).map (x :: ·)

theorem mem_seqs {α : Type} [DecidableEq α] {xs : List α} (hx : ∀ x, x ∈ xs) : ∀ {n : Nat} {l : List α}, l.Nodup →
    l.length ≤ n → l ∈ seqs xs n
  | 0, [], _, _ => List.mem_cons_self
  | _ + 1, [], _, _ => List.mem_cons_self
  | n + 1, x :: l, h, hl => by
    obtain ⟨hn, h⟩ := List.nodup_cons.mp h
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx x,
      List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩)
    · exact mem_seqs hx h (Nat.le_of_succ_le_succ hl)
    · rw [decide_eq_false hn]; rfl

theorem nodup_of_mem_seqs {α : Type} [DecidableEq α] {xs : List α} : ∀ {n : Nat} {l : List α}, l ∈ seqs xs n → l.Nodup
  | 0, _, h => by cases List.mem_singleton.mp h; exact List.nodup_nil
  | n + 1, l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.nodup_nil
    · obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l₁, h₁, rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁, hx⟩ := List.mem_filter.mp h₁
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_of_mem_seqs h₁⟩
      rw [decide_eq_true hm] at hx
      cases hx

/-- A list without repetitions is no longer than a list that has all its members. -/
theorem length_le_of_nodup {α : Type} : ∀ {l xs : List α}, l.Nodup → (∀ x ∈ l, x ∈ xs) → l.length ≤ xs.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, xs, h, hs => by
    obtain ⟨hn, h⟩ := List.nodup_cons.mp h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hs x List.mem_cons_self)
    have ih : l.length ≤ (s ++ t).length := length_le_of_nodup h fun y hy => by
      rcases List.mem_append.mp (hs y (List.mem_cons_of_mem _ hy)) with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hy hn
        · exact List.mem_append_right _ h
    rw [List.length_append] at ih
    rw [List.length_append]
    exact Nat.succ_le_succ ih

/-- A client of a shared value, with the type of its result. -/
abbrev Test (a : Ty) : Type := (b : Ty) × Tm [.shared a] b

/-- The test for a sequence, if it isn't empty. -/
def testOf {a : Ty} : List (Leaf a) → Option (Test a)
  | [] => none
  | l :: ls => some ⟨_, tup l ls⟩

/-- **The basis for a type**: a finite list of clients. -/
def tests (a : Ty) : List (Test a) := (seqs (Leaf.all a) (Leaf.all a).length).filterMap testOf

/-- The list has the tests of `Tested`. -/
theorem tested_tests {a : Ty} {e e' : Tm [] a} :
    Tested e e' ↔ ∀ t ∈ tests a, Agree (.letS e t.2) (.letS e' t.2) := by
  constructor
  · intro h t ht
    obtain ⟨ls, hs, ht⟩ := List.mem_filterMap.mp ht
    cases ls with
    | nil => cases ht
    | cons l ls => cases ht; exact h l ls (nodup_of_mem_seqs hs)
  · intro h l ls hn
    refine h ⟨_, tup l ls⟩ (List.mem_filterMap.mpr ⟨l :: ls, mem_seqs Leaf.mem_all hn ?_, rfl⟩)
    exact length_le_of_nodup hn fun x _ => x.mem_all

/-- **Finitely many clients decide every client**: one for each order in which the bits of the value can be asked
for. Programs with the value shared, and programs that run it at each use. -/
theorem tests_iff {a : Ty} {e e' : Tm [] a} : (∀ t ∈ tests a, Agree (.letS e t.2) (.letS e' t.2)) ↔
    (∀ {b : Ty} (t : Tm [.shared a] b), Agree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : Tm [.code a] b), Agree (.letN e t) (.letN e' t)) :=
  tested_tests.symm.trans tested_iff

/-! ## The first grammar among the clients -/

/-- To consume a shared value once is to consume the program itself: the target terms are the same. -/
theorem tr_plug_var (lvl : Nat) {a : Ty} (e : Tm [] a) (s : Supply) (n : Nat) : ∀ {b : Ty} (k : Client false a b),
    tr kics lvl (k.plug (.var .here)) (.cons (b := .shared a) (tr kics lvl e .nil s n) .nil) s n =
      tr kics lvl (k.plug e) .nil s n
  | _, .hole => rfl
  | _, .fst k => congrArg (kics.fst lvl) (tr_plug_var lvl e s n k)
  | _, .snd k => congrArg (kics.snd lvl) (tr_plug_var lvl e s n k)
  | _, .post f k => congrArg (kics.ite (a := .bit) lvl (fun _ => kics.lit (f false)) fun _ => kics.lit (f true))
      (tr_plug_var lvl e s n k)
  | _, .const _ => rfl

theorem plug_var_sites {a : Ty} : ∀ {b : Ty} (k : Client false a b),
    (k.plug (Γ := [.shared a]) (.var .here)).sites = 0
  | _, .hole => rfl
  | _, .fst k => plug_var_sites k
  | _, .snd k => plug_var_sites k
  | _, .post _ k => by
    show (k.plug _).sites + 0 + 0 = 0
    rw [plug_var_sites k]
  | _, .const _ => rfl

/-- A client without choices, over a shared value: the reading of its run, with the value numbered at the root. -/
theorem run_shared_root {a b : Ty} (e : Tm [] a) (t : Tm [.shared a] b) (ht : t.sites = 0) (ks : List Bool) :
    Same (placeOf e) (Log (placeOf e)) (run (.letS e t) ks)
      (whole b (tr kics 0 t (.cons (b := .shared a) (target e 0) .nil) Supply.root 0) [] ks) := by
  have h₀ : ∀ {k}, ¬ k < 0 + t.sites := fun {k} => by rw [ht]; exact Nat.not_lt_zero k
  exact run_shared e t 0 (placeOf_placed e) (fun _ _ hk => (h₀ hk).elim) (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim) ks

/-- **The first grammar is the clients that use the shared value once** (or not at all). -/
theorem agree_shared {a b : Ty} (k : Client false a b) (e e' : Tm [] a) :
    Agree (.letS e (k.plug (.var .here))) (.letS e' (k.plug (.var .here))) ↔ Agree (k.plug e) (k.plug e') := by
  have key : ∀ (e : Tm [] a) ks, Same (placeOf e) (Log (placeOf e)) (run (.letS e (k.plug (.var .here))) ks)
      (whole b (target (k.plug e) 0) [] ks) := fun e ks => by
    have h := run_shared_root e _ (plug_var_sites k) ks
    rw [show tr kics 0 (k.plug (.var .here)) (.cons (b := .shared a) (target e 0) .nil) Supply.root 0 =
      target (k.plug e) 0 from tr_plug_var 0 e Supply.root 0 k] at h
    exact h
  have key' : ∀ (e : Tm [] a) ks, Same (placeOf e) (Log (placeOf e)) (run (k.plug e) ks)
      (whole b (target (k.plug e) 0) [] ks) := fun e ks => run_placed _ 0 (k.plug_placed (placeOf_placed e)) ks
  constructor
  · exact fun h ks => (outcome_iff (key' e ks) (key' e' ks)).mpr ((outcome_iff (key e ks) (key e' ks)).mp (h ks))
  · exact fun h ks => (outcome_iff (key e ks) (key e' ks)).mpr ((outcome_iff (key' e ks) (key' e' ks)).mp (h ks))

/-! ## A pair of bits -/

section Bits

/-- The shared pair. -/
abbrev thePair : Tm [.shared (.pair .bit .bit)] (.pair .bit .bit) := .var .here
/-- Both bits, the first one first. -/
def forward : Tm [.shared (.pair .bit .bit)] (.pair .bit .bit) := .pair (.fst thePair) (.snd thePair)
/-- **Both bits, the second one first.** -/
def backward : Tm [.shared (.pair .bit .bit)] (.pair .bit .bit) := .pair (.snd thePair) (.fst thePair)

/-- To ask for the whole pair is to ask for the first bit and then for the second. -/
theorem agree_forward (e e' : Tm [] (.pair .bit .bit)) :
    Agree (.letS e forward) (.letS e' forward) ↔ Agree e e' := by
  have key : ∀ (e : Tm [] (.pair .bit .bit)) ks, Same (placeOf e) (Log (placeOf e)) (run (.letS e forward) ks)
      (whole _ (target e 0) [] ks) := fun e ks => by
    have h := run_shared_root e forward rfl ks
    rw [whole_pair (target e 0) [] ks (bind_not_bad (target_demand e 0 ks (Leaf.first _)))]
    exact h
  constructor
  · exact fun h ks => (outcome_iff (run_log e 0 ks) (run_log e' 0 ks)).mpr
      ((outcome_iff (key e ks) (key e' ks)).mp (h ks))
  · exact fun h ks => (outcome_iff (key e ks) (key e' ks)).mpr
      ((outcome_iff (run_log e 0 ks) (run_log e' 0 ks)).mp (h ks))

/-- The four sequences of the two bits. -/
theorem tested_bits {e e' : Tm [] (.pair .bit .bit)} : Tested e e' ↔
    Agree (.letS e (.fst thePair)) (.letS e' (.fst thePair)) ∧
      Agree (.letS e (.snd thePair)) (.letS e' (.snd thePair)) ∧
      Agree (.letS e forward) (.letS e' forward) ∧ Agree (.letS e backward) (.letS e' backward) := by
  constructor
  · intro h
    exact ⟨h (.fst .bit) [] (by decide), h (.snd .bit) [] (by decide), h (.fst .bit) [.snd .bit] (by decide),
      h (.snd .bit) [.fst .bit] (by decide)⟩
  · rintro ⟨h₁, h₂, h₁₂, h₂₁⟩
    have one : ∀ l : Leaf (.pair .bit .bit), l = .fst .bit ∨ l = .snd .bit := fun
      | .fst .bit => .inl rfl
      | .snd .bit => .inr rfl
    intro l ls hn
    rcases one l with rfl | rfl
    · match ls, hn with
      | [], _ => exact h₁
      | m :: ls, hn =>
        rcases one m with rfl | rfl
        · exact absurd List.mem_cons_self (List.nodup_cons.mp hn).1
        · match ls, hn with
          | [], _ => exact h₁₂
          | m :: ls, hn =>
            obtain ⟨h, h'⟩ := List.nodup_cons.mp hn
            rcases one m with rfl | rfl
            · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) h
            · exact absurd List.mem_cons_self (List.nodup_cons.mp h').1
    · match ls, hn with
      | [], _ => exact h₂
      | m :: ls, hn =>
        rcases one m with rfl | rfl
        · match ls, hn with
          | [], _ => exact h₂₁
          | m :: ls, hn =>
            obtain ⟨h, h'⟩ := List.nodup_cons.mp hn
            rcases one m with rfl | rfl
            · exact absurd List.mem_cons_self (List.nodup_cons.mp h').1
            · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) h
        · exact absurd List.mem_cons_self (List.nodup_cons.mp hn).1

/-- **Four tests for a pair of bits.** Two closed programs agree under every client, with the pair shared or run at
each use, if and only if they agree as whole pairs, in each projection, and when a client that shares the pair asks
for the second bit before the first. -/
theorem bits_iff {e e' : Tm [] (.pair .bit .bit)} :
    (Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e') ∧
      Agree (.letS e backward) (.letS e' backward)) ↔
    (∀ {b : Ty} (t : Tm [.shared (.pair .bit .bit)] b), Agree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : Tm [.code (.pair .bit .bit)] b), Agree (.letN e t) (.letN e' t)) := by
  rw [← tested_iff, tested_bits, agree_forward]
  have h₁ := agree_shared (.fst .hole) e e'
  have h₂ := agree_shared (.snd .hole) e e'
  constructor
  · rintro ⟨h, h', h'', h₃⟩
    exact ⟨h₁.mpr h', h₂.mpr h'', h, h₃⟩
  · rintro ⟨h', h'', h, h₃⟩
    exact ⟨h, h₁.mp h', h₂.mp h'', h₃⟩

end Bits

/-! ## Agreement from finitely many runs -/

/-- The lists of alternatives with at most `n` members. -/
def inputs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: ((inputs n).map (false :: ·) ++ (inputs n).map (true :: ·))

theorem mem_inputs : ∀ {n : Nat} {ks : List Bool}, ks.length ≤ n → ks ∈ inputs n
  | 0, [], _ => List.mem_cons_self
  | _ + 1, [], _ => List.mem_cons_self
  | n + 1, k :: ks, h => by
    have ih := mem_inputs (Nat.le_of_succ_le_succ h)
    refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
    cases k
    · exact .inl (List.mem_map_of_mem ih)
    · exact .inr (List.mem_map_of_mem ih)

/-- The run has a result. -/
def ended {α : Type} : Out α → Bool
  | .ok _ _ _ => true
  | _ => false

/-- A run with a result has it for each longer list. -/
theorem outcome_longer {a : Ty} {e : Tm [] a} {ks : List Bool} {v : Val a} {l : List Event} {r : List Bool}
    (h : outcome (run e ks) = .ok v l r) (more : List Bool) : outcome (run e (ks ++ more)) = .ok v l (r ++ more) := by
  cases hr : run e ks with
  | ok w s =>
    rw [hr] at h
    obtain ⟨rfl, rfl, rfl⟩ := Out.ok.inj h
    rw [run_local e ks more hr]
    rfl
  | need i => rw [hr] at h; cases h
  | stuck => rw [hr] at h; cases h

/-- What `agree_of_bound` checks. -/
def agreeTo {a : Ty} (n : Nat) (e e' : Tm [] a) : Bool :=
  (inputs n).all fun ks => decide (outcome (run e ks) = outcome (run e' ks)) &&
    (decide (ks.length < n) || ended (outcome (run e ks)))

/-- **Agreement from finitely many runs**: those on the lists up to the length `n`, if all runs of that length end. -/
theorem agree_of_bound {a : Ty} {e e' : Tm [] a} (n : Nat) (h : agreeTo n e e' = true) : Agree e e' := by
  have h := List.all_eq_true.mp h
  have key : ∀ ks : List Bool, ks.length ≤ n → outcome (run e ks) = outcome (run e' ks) ∧
      (ks.length < n ∨ ended (outcome (run e ks)) = true) := fun ks hk => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp (h ks (mem_inputs hk))
    exact ⟨of_decide_eq_true h₁, (Bool.or_eq_true_iff.mp h₂).imp of_decide_eq_true id⟩
  intro ks
  rcases Nat.le_total ks.length n with hk | hk
  · exact (key ks hk).1
  · have hl : (ks.take n).length = n := by rw [List.length_take]; exact Nat.min_eq_left hk
    obtain ⟨h₁, h₂⟩ := key (ks.take n) (Nat.le_of_eq hl)
    rcases h₂ with h₂ | h₂
    · exact absurd h₂ (by rw [hl]; exact Nat.lt_irrefl n)
    · cases ho : outcome (run e (ks.take n)) with
      | ok v l r =>
        have h₃ := outcome_longer ho (ks.drop n)
        have h₄ := outcome_longer (h₁.symm.trans ho) (ks.drop n)
        rw [List.take_append_drop] at h₃ h₄
        exact h₃.trans h₄.symm
      | need i => rw [ho] at h₂; cases h₂
      | stuck => rw [ho] at h₂; cases h₂

end Cleap.Trace.Obs
