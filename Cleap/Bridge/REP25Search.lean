import Cleap.Bridge.REP25Label

/-!
# Cleap.Bridge.REP25Search: a renaming of roots and a labelled round (step REP25)

* **One renaming for the program and the context**: the whole labelled round commutes, as an equation, for every solver, credit and
  budget (`searchB_ren`). The names that the program makes later are renamed with it, so no freshness is needed.
* **A renaming for each waiting branch**, with a program that mentions none of the exchanged names and a context that doesn't tell them
  apart: the answers come in the same order with **equal** labels (`round_moved`, `labels_moved`). REP13's `round_hidden` lets the maps
  differ as well, and then the labels need a later credit.
-/

namespace Cleap.REP25

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10 Cleap.REP13 Cleap.REP19

variable {ρ : Renaming}

/-- The result of a labelled round with its names renamed. Labels, flags, counts and the order stay. -/
def renSearch (ρ : Renaming) (r : BSearchResult N.L) : BSearchResult N.L :=
  ⟨r.candidates.map fun c => ⟨renAns (ρ := ρ) c.answer, c.label⟩, r.flags, r.refused.map (renR (ρ := ρ)), r.nodes⟩

/-- **A labelled round commutes with the renaming.** -/
theorem searchB_ren (S : TypingCtx) (s : List Atom → Verdict) (f : Nat) (t : N.L) (n : Nat) :
    searchB (renS ρ S) s f (renT ρ t) n = renSearch ρ (searchB S s f t n) := by
  have e : bbfs (renS ρ S) (renT ρ t) n [Branch.root] [] ⟨[], Flags.none, [], 0⟩ =
      renRes (ρ := ρ) (bbfs S t n [Branch.root] [] ⟨[], Flags.none, [], 0⟩) :=
    bbfs_ren S t n [Branch.root] [] ⟨[], Flags.none, [], 0⟩
  unfold searchB
  rw [e]
  generalize bbfs S t n [Branch.root] [] ⟨[], Flags.none, [], 0⟩ = r
  have cs : (renRes (ρ := ρ) r).answers.reverse.filterMap
        (fun x => (leafLabel (renS ρ S) s f x.branch).map (Candidate.mk x ·)) =
      (r.answers.reverse.filterMap fun x => (leafLabel S s f x.branch).map (Candidate.mk x ·)).map
        fun c => ⟨renAns (ρ := ρ) c.answer, c.label⟩ := by
    simp only [renRes, ← List.map_reverse, List.filterMap_map, List.map_filterMap, Function.comp_def, renAns, leafLabel_ren, Option.map_map]
  simp only [cs, renSearch, List.any_map, Function.comp_def]
  rfl

/-- So a client that reads labels, flags, counts and values without names sees no difference. -/
theorem searchB_seen (S : TypingCtx) (s : List Atom → Verdict) (f : Nat) (t : N.L) (n : Nat) :
    let x := searchB S s f t n
    let y := searchB (renS ρ S) s f (renT ρ t) n
    y.candidates.map (·.label) = x.candidates.map (·.label) ∧ y.flags = x.flags ∧ y.nodes = x.nodes ∧ y.exhaustive = x.exhaustive := by
  simp only [searchB_ren, renSearch, List.map_map, Function.comp_def, BSearchResult.exhaustive, List.isEmpty_map, and_self]

/-! ## A renaming for each branch -/

/-- `c` is `b` with other hidden names: the program mentions none of the names that change, and the context treats them alike. -/
def Moved (S : TypingCtx) (t : N.L) (b c : Branch) : Prop := ∃ ρ : Renaming, AllT ρ.Fixes t ∧ renS ρ S = S ∧ c = renB ρ b

def MovedAnswer (S : TypingCtx) (t : N.L) (x y : BAnswer N.L) : Prop :=
  ∃ ρ : Renaming, AllT ρ.Fixes t ∧ renS ρ S = S ∧ y = renAns (ρ := ρ) x

structure MovedResult (S : TypingCtx) (t : N.L) (r s : BResult N.L) : Prop where
  answers : Pointwise (MovedAnswer S t) r.answers s.answers
  flags : r.flags = s.flags
  refused : r.refused = s.refused
  nodes : r.nodes = s.nodes

variable (S : TypingCtx)

theorem visit_moved {t : N.L} {b c : Branch} (h : Moved S t b c) {r s : BResult N.L} (q : MovedResult S t r s) :
    Pointwise (Moved S t) (bvisit S t b r).1 (bvisit S t c s).1 ∧ MovedResult S t (bvisit S t b r).2 (bvisit S t c s).2 := by
  obtain ⟨ρ, f, e, rfl⟩ := h
  have p := bprobe_ren (ρ := ρ) b t
  rw [renT_fixed f] at p
  have d := bdecide_ren (ρ := ρ) S b (N.L.bprobe b t)
  rw [e, ← p] at d
  have same : (bdecide S (renB ρ b) (N.L.bprobe (renB ρ b) t)).2 = (bdecide S b (N.L.bprobe b t)).2 := by
    rw [d]
    have key := @key_fixed ρ b t f
    generalize N.L.bprobe b t = u at key
    cases u with
    | post g a =>
      simp only [bdecide]
      cases preparePost S b.map a with
      | ok _ => rfl
      | refused r => simp only [Option.map_some, renR, key (.inl rfl)]
    | clash g a => exact congrArg some (congrArg (Refusal.mk · _) (key (.inr rfl)))
    | _ => rfl
  have kids : Pointwise (Moved S t) (bdecide S b (N.L.bprobe b t)).1 (bdecide S (renB ρ b) (N.L.bprobe (renB ρ b) t)).1 := by
    rw [d]
    generalize (bdecide S b (N.L.bprobe b t)).1 = l
    induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons ⟨ρ, f, e, rfl⟩ ih
  refine ⟨kids, ?_⟩
  show MovedResult S t (bnote b r (N.L.bprobe b t) (bdecide S b (N.L.bprobe b t)).2)
    (bnote (renB ρ b) s (N.L.bprobe (renB ρ b) t) (bdecide S (renB ρ b) (N.L.bprobe (renB ρ b) t)).2)
  rw [same, p]
  generalize (bdecide S b (N.L.bprobe b t)).2 = o
  generalize N.L.bprobe b t = u
  obtain ⟨a, g, w, n⟩ := q
  cases u <;> simp only [renP, bnote, g, w, n]
  case value v => exact ⟨.cons ⟨ρ, f, e, rfl⟩ a, rfl, rfl, rfl⟩
  all_goals exact ⟨a, rfl, rfl, rfl⟩

/-- **A round, with other hidden names in each waiting branch**, for every program, good or not. -/
theorem round_moved (t : N.L) : ∀ (k : Nat) {F F' B B' : List Branch} {r s : BResult N.L},
    Pointwise (Moved S t) F F' → Pointwise (Moved S t) B B' → MovedResult S t r s →
      MovedResult S t (bbfs S t k F B r) (bbfs S t k F' B' s)
  | 0, _, _, _, _, _, _, f, b, q => by
    cases f <;> cases b <;> simp only [bbfs]
    · exact q
    all_goals exact ⟨q.answers, by rw [q.flags], q.refused, q.nodes⟩
  | k + 1, _, _, _, _, _, _, f, b, q => by
    cases f with
    | cons h f =>
      have v := visit_moved S h q
      exact round_moved t k f (v.1.reverse.append b) v.2
    | nil =>
      have b := b.reverse
      simp only [bbfs]
      revert b
      generalize List.reverse _ = B
      generalize List.reverse _ = B'
      intro b
      cases b with
      | nil => exact q
      | cons h f =>
        have v := visit_moved S h q
        exact round_moved t k f v.1.reverse v.2

/-- **The labels are equal, answer by answer**, for every solver and credit. -/
theorem labels_moved {t : N.L} {r r' : BResult N.L} (h : MovedResult S t r r') (s : List Atom → Verdict) (f : Nat) :
    r'.answers.map (fun x => leafLabel S s f x.branch) = r.answers.map fun x => leafLabel S s f x.branch := by
  have one : ∀ {x y : BAnswer N.L}, MovedAnswer S t x y → leafLabel S s f y.branch = leafLabel S s f x.branch := by
    rintro x _ ⟨ρ, _, e, rfl⟩
    have := leafLabel_ren (ρ := ρ) S s f x.branch
    rwa [e] at this
  obtain ⟨a, _, _, _⟩ := h
  generalize r.answers = l at a
  generalize r'.answers = l' at a
  induction a with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, one x, ih]

end Cleap.REP25
