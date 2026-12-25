import Cleap.Bridge.M34Find

/-!
# Cleap.Bridge.M40Point: results by splitting, without exporting a split (step M40, an experiment)

doc/TASK-LEAN-AFTER-625.md M40; doc/reports/REPORT-M40.md. Step M34 found that splits pay for finding solutions, and hardly for exclusions. So here a
split is a way to search and nothing else: **what a search hands over is a list of numbers**, and the original term decides whether they are a result.
**No rule, table or command reads this module.**

* `Proposal`, `Proposer`: what a search may say of some rows. It has no form for a tree, a derivation or an exclusion, so none can get out.
* `splits`: step M34's finder with everything but its numbers thrown away. `dive`: the same splits with the simplex method alone, because a search that
  keeps no evidence needs none of step M30's facts. `boxes`: the search of step M21, which doesn't split.
* `matched`: a search without splits that gets the work that a search with splits used (`matched_le`). `orThen`: two searches in turn.
* `recoverAny`, `recoverValue`: the numbers checked on the **term**, by the checks of the steps M26 and M21. **No fact about a search is a premise**
  (`recoverAny_sound`, `recoverValue_sound`). In the grammar of those steps, numbers that satisfy the rows are never refused (`recoverAny_of_rows`,
  `recoverValue_of_rows`).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M40Point

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable (Member)
open Cleap.Bridge.M21Point (Swept sweep Readable reachOk_of_rows accept accept_ok)
open Cleap.Bridge.M26Answer (Answer Evaluable answer? answer?_of_rows)

/-! ## What a search may say -/

/-- **What a search hands over.** Only `numbers` asks for anything, and it is a claim that has yet to be checked. The other two say nothing about the
rows: an exclusion needs evidence, and there is no place for it here. -/
inductive Proposal where
  /-- One number for each unknown, in the order of the rows (innermost binder first). -/
  | numbers (y : List Nat)
  /-- The search went through all that it meant to try. **This isn't an exclusion.** -/
  | ended
  /-- A budget was used up. -/
  | spent
  deriving DecidableEq, Repr

/-- What a search did. The two units differ: a step changes every row of a table, and a number tried is put into every row. -/
structure Effort where
  splits : Nat := 0
  /-- Steps of the simplex method. -/
  steps : Nat := 0
  /-- Numbers tried for one unknown. -/
  tried : Nat := 0
  deriving DecidableEq, Repr

/-- A search, for `n` unknowns and some rows. **Any function will do**: nothing is assumed of it. -/
abbrev Proposer := (n : Nat) → List Con → Proposal × Effort

/-! ## The searches -/

/-- What is left of a reply of step M34. The tree of an exclusion and the proof about a point are dropped. -/
def ofReply {n : Nat} {gs : List Con} : M34Find.Reply n gs → Proposal
  | .point y .. => .numbers y
  | .excluded .. => .ended
  | .stopped (.splits _) | .stopped (.finder .pivots) => .spent
  | .stopped _ => .ended

/-- **Step M34's splits, to find numbers only.** With `splits := 0` this is step M30's finder. -/
def splits (lim : M34Find.Limits) : Proposer := fun n gs =>
  let (r, w) := M34Find.find lim n gs
  (ofReply r, { splits := w.splits, steps := w.pivots })

/-- The first side's proposal, or else the second's. The second side is asked only where the first has no numbers. -/
def Proposal.orElse : Proposal → Proposal → Proposal
  | .numbers y, _ | _, .numbers y => .numbers y
  | .ended, .ended => .ended
  | _, _ => .spent

/-- The tree of `dive`. The first number bounds the depth, for the recursion alone. -/
def descend (n : Nat) : Nat → M34Find.Left → List Con → Proposal × M34Find.Left
  | depth, left, gs =>
    match (M30Bound.start n (gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)))).settle left.pivots with
    | (.spent, pivots) => (.spent, { left with pivots })
    | (.clash .., pivots) => (.ended, { left with pivots })
    | (.reached t, pivots) => match t.corner n with
      | some y => (.numbers y, { left with pivots })
      | none => match depth, left.splits, M34Find.fraction n t with
        | _, _, none => (.ended, { left with pivots })
        | 0, _, _ | _, 0, _ => (.spent, { left with pivots })
        | depth + 1, splits + 1, some (j, k) =>
          match descend n depth ⟨splits, pivots⟩ (M34Split.below n j k gs) with
          | (.numbers y, left) => (.numbers y, left)
          | (p, left) => let (q, left) := descend n depth left (M34Split.above n j k gs); (p.orElse q, left)

/-- **The same splits without step M30**: go to a corner, take it if its numbers are whole, and otherwise split where step M34 does. -/
def dive (splits pivots : Nat) : Proposer := fun n gs =>
  let (p, left) := descend n splits ⟨splits, pivots⟩ gs
  (p, { splits := splits - left.splits, steps := pivots - left.pivots })

/-- **The search without splits**: the boxes of step M21 with their sides in turn, and `work` numbers in all. -/
def boxes (sides : List Nat) (work : Nat) : Proposer := fun n gs =>
  match sweep n gs sides none work with
  | .found _ y left => (.numbers y, { tried := work - left })
  | .missed _ left => (.ended, { tried := work - left })
  | .spent .. => (.spent, { tried := work })

/-- **Equal work**: the boxes, with `rate` numbers for each simplex step that `p` used on the same rows. -/
def matched (rate : Nat) (sides : List Nat) (p : Proposer) : Proposer := fun n gs => boxes sides (rate * (p n gs).2.steps) n gs

theorem boxes_le (sides : List Nat) (work n : Nat) (gs : List Con) : (boxes sides work n gs).2.tried ≤ work := by
  unfold boxes
  split
  · exact Nat.sub_le _ _
  · exact Nat.sub_le _ _
  · exact Nat.le_refl _

/-- **The comparison can't favour the search without splits**: it never has more than its share. -/
theorem matched_le (rate : Nat) (sides : List Nat) (p : Proposer) (n : Nat) (gs : List Con) :
    (matched rate sides p n gs).2.tried ≤ rate * (p n gs).2.steps := boxes_le _ _ _ _

/-- Numbers from anywhere, such as a file. -/
def given (y : List Nat) : Proposer := fun _ _ => (.numbers y, {})

/-- The second search on what the first leaves without numbers, with the work of both. -/
def orThen (p q : Proposer) : Proposer := fun n gs =>
  match p n gs with
  | (.numbers y, w) => (.numbers y, w)
  | (r, w) => let (s, v) := q n gs; (r.orElse s, ⟨w.splits + v.splits, w.steps + v.steps, w.tried + v.tried⟩)

/-! ## Checked on the original term -/

/-- **What comes back for a request.** `R` is the reason type of the check, `A` its evidence. There is no form for "no result". -/
inductive Outcome (A R : Type) where
  | found (x : A)
  /-- Numbers were handed over, and the term refuses them. -/
  | refused (y : List Nat) (why : R)
  /-- Nothing was handed over. **It says nothing about the request**: whoever wants an exclusion has to look for its evidence. -/
  | open (spent : Bool)

section Request

variable {Γ : Ctx} {a : Ty}

def outcome {A R : Type} (check : List Nat → Except R A) : Proposal → Outcome A R
  | .numbers y => match check y with
    | .ok x => .found x
    | .error r => .refused y r
  | .ended => .open false
  | .spent => .open true

/-- **A request for any result**: the search sees the rows of the guards, and the check sees the term. -/
def recoverAny (p : Proposer) (ρ : Env Γ) (e : Tm Γ a) : Outcome (Answer ρ e) M26Answer.Refusal :=
  outcome (answer? ρ e) (p (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2).1

/-- **A request for one value.** -/
def recoverValue (p : Proposer) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Outcome (Member ρ e v) M21Point.Refusal :=
  outcome (fun y => accept ρ e v ⟨y, "M40"⟩) (p (valueSystem ρ e v).1 (valueSystem ρ e v).2).1

def Outcome.isFound {A R : Type} : Outcome A R → Bool
  | .found _ => true
  | _ => false

theorem Outcome.get {A R : Type} : ∀ {o : Outcome A R}, o.isFound = true → Nonempty A
  | .found x, _ => ⟨x⟩

variable {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {p : Proposer}

/-- **What was found is a result of the original term, whatever the search does.** -/
theorem recoverAny_sound (h : (recoverAny p ρ e).isFound = true) : ∃ v, Total v ∧ Derives ρ e v :=
  let ⟨x⟩ := Outcome.get h
  ⟨x.value, x.total, x.derives⟩

theorem recoverValue_sound (h : (recoverValue p ρ e v).isFound = true) : Derives ρ e v :=
  let ⟨m⟩ := Outcome.get h
  m.reach.derives

/-- **A request without a result is never answered**, by no search. -/
theorem recoverAny_of_excl (h : Cleap.Bridge.AbsRules.Excl ρ e) : (recoverAny p ρ e).isFound = false :=
  Bool.eq_false_iff.mpr fun hf => let ⟨v, hv, hd⟩ := recoverAny_sound hf; h v hv hd

/-- **In the grammar of step M26 the term refuses no solution of the rows.** So a refusal there shows a fault of the search. -/
theorem recoverAny_of_rows (hg : Evaluable ρ e = true) {y : List Nat} {w : Effort}
    (hp : p (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 = (.numbers y, w))
    (hl : y.length = (system (numIx ρ) 0 e).1) (hy : Sol (system (numIx ρ) 0 e).2 y) : (recoverAny p ρ e).isFound = true := by
  obtain ⟨x, hx, -⟩ := answer?_of_rows hg hl hy
  unfold recoverAny
  rw [hp]
  show (outcome (answer? ρ e) (.numbers y)).isFound = true
  unfold outcome
  simp only [hx]
  rfl

/-- The same for one value, in the grammar of step M21. -/
theorem recoverValue_of_rows (hg : Readable ρ e v = true) {y : List Nat} {w : Effort}
    (hp : p (valueSystem ρ e v).1 (valueSystem ρ e v).2 = (.numbers y, w))
    (hl : y.length = (valueSystem ρ e v).1) (hy : Sol (valueSystem ρ e v).2 y) : (recoverValue p ρ e v).isFound = true := by
  obtain ⟨m, hm, -⟩ := accept_ok (s := ⟨y, "M40"⟩) (reachOk_of_rows hg hl hy)
  unfold recoverValue
  rw [hp]
  show (outcome (fun y => accept ρ e v ⟨y, "M40"⟩) (.numbers y)).isFound = true
  unfold outcome
  simp only [hm]
  rfl

end Request

/-! ## What the searches keep to -/

/-- **`splits` hands over only solutions of the rows**: that is what the reply of step M34 has a proof of. -/
theorem splits_sol {lim : M34Find.Limits} {n : Nat} {gs : List Con} {y : List Nat} (h : (splits lim n gs).1 = .numbers y) :
    y.length = n ∧ Sol gs y := by
  unfold splits at h
  generalize M34Find.find lim n gs = r at h
  obtain ⟨r, w⟩ := r
  cases r with
  | point z hl hz => cases h; exact ⟨hl, hz⟩
  | excluded => cases h
  | stopped why =>
    cases why with
    | splits | noFraction => cases h
    | finder s => cases s <;> cases h

/-- **So do the boxes**, by what step M21 proves of them. -/
theorem boxes_sol {sides : List Nat} {work n : Nat} {gs : List Con} {y : List Nat} (h : (boxes sides work n gs).1 = .numbers y) :
    y.length = n ∧ Sol gs y := by
  have hs := M21Point.sweep_says (n := n) (gs := gs) (sides := sides) (c := none) (left := work) nofun
  unfold boxes at h
  generalize sweep n gs sides none work = r at h hs
  cases r with
  | found B z l => cases h; exact ⟨hs.1, hs.2.2.1⟩
  | missed | spent => cases h

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **In the grammar nothing that step M34 finds is lost by the check on the term.** So the recoveries are the same requests, one for one. -/
theorem splits_kept (hg : Evaluable ρ e = true) (lim : M34Find.Limits) :
    (recoverAny (splits lim) ρ e).isFound = (M34Find.seek lim ρ e).1.solves := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    unfold recoverAny splits at h
    unfold M34Find.seek
    generalize M34Find.find lim _ _ = r at h ⊢
    obtain ⟨r, w⟩ := r
    cases r with
    | point => rfl
    | excluded => cases h
    | stopped why =>
      cases why with
      | splits | noFraction => cases h
      | finder s => cases s <;> cases h
  · intro h
    cases hr : M34Find.find lim (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 with
    | mk r w =>
      unfold M34Find.seek at h
      rw [hr] at h
      cases r with
      | point y hl hy =>
        exact recoverAny_of_rows (y := y) (w := { splits := w.splits, steps := w.pivots }) hg (by unfold splits; rw [hr]; rfl) hl hy
      | excluded | stopped => cases h

end Request

end Cleap.Bridge.M40Point
