# Task brief: step V23 (occurrences written beside the lift, for `List.filter`, in comparison mode)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` (section 2), and `doc/DESIGN.md` Q25

**Near the root:** nothing. New modules downstream of the lifter. The call's identity comes from `doc/TASK-P22.md`; parts V23.1 to V23.3 don't need it.

## Goal and scope

`doc/NOTE-G3-LIFTER.md` proposes that the lifter write its occurrences first, as a typed term, and that the unit be generated from the term. The review answers the note's five questions as the note recommends. This step builds the term, its meaning, its runs and its two translations, and compares all of them with what production makes today. **Nothing in production changes and no refusal is lifted.**

Parts, in stop order:

- **V23.1** The term, its value and its runs, with S1 to S3.
- **V23.2** Adequacy from the term, joined to the exact obligation.
- **V23.3** `emit` and `read`, with S4 and S5.
- **V23.4** The term made from the source, compared with the present unit.
- **V23.5** The encoding for `List.zipWith`, written down and not built.

You may edit new `Cleap/Bridge/V23*.lean`, `doc/NOTE-G3-LIFTER.md` and `doc/BOUNDARY-G3.md`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0 (the appendix): a term with separate contexts for results and for delayed computations, its value, its runs with the arms taken and the address of each, and adequacy by induction on the term.

- **`den_congr`:** two interpretations that agree at the supplies a term writes give it one value (`propext`, `Quot.sound`). For `filter` this gives V20's condition with no separate proof for each class, so it is the review's preferred route.
- **The runs tell apart what a reading of the finished body can't.** One bound result read twice is one run. A delayed computation run in each of two arms is two runs that no execution makes together. One run twice on a path is two runs together, and is refused, also when the call is inside a second delayed computation. A binding that isn't used is one run, a delayed one none.
- The prototype has the operations of `filter` only and takes the digits as numbers. It is a start, not the interface.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Emitted, not interpreted (Q1) | The unit's arm is written by `emit`. The interpreter stays, small and independent: S4 is proved against it for each unit, S5 is computed. |
| W2 | Two contexts | A result can't be run and a delayed computation can't be read: the types forbid it. No conversion between them is offered. |
| W3 | What a run is | The path of arms, each with the address of its selection; the address of the execution **through the runs of delayed computations it is inside**; the call. Two runs of one delayed computation are two. |
| W4 | On one path | S1 is stated on runs: two that no selection separates don't have one supply, whether they call the recursion or the predicate. Runs in arms that exclude each other may share one, and so may two reads of one result. |
| W5 | What S1 to S3 describe | Allocation and sharing in the body before inlining. They say nothing of how often compiled code evaluates anything, and the report doesn't call it a count of evaluations. |
| W6 | The bridge | From S1 to S3 and `den_congr` to the exact statement that G3 protects, for the unit named. V20's theorem for `filter` stays as a regression, proved again from the term. |
| W7 | What S5 compares | Terms, by decidable equality, before any reduction of the emitted body. Bindings keep their order; an unused binding stays; metadata and binder names are ignored; instances and universe levels are not. Written down with the reader. |
| W8 | A disagreement (Q2) | Between the two readings: only the exception to G3 is refused, and both terms are shown. A term that isn't well formed, a proof of S4 that fails or a declaration that Lean rejects still fails the generation. |
| W9 | Where the term comes from | A translation from the source, in a new module, not the present reader run on the present unit: that would be one reading twice. `emit e` is then compared with the arm production has. Equal for every unit of the class, a later switch changes no generated code. |
| W10 | `zipWith` (Q3) | Written down before the interface is fixed: a recursion under two arrows is a call with two supplies, given in order; a selection may bind two fields, so an arm's context grows by a list of types. Show that the term's type has room for both without a change to the forms of `filter`. |
| W11 | Names of calls (Q4) | From P22's record when it has landed, compared with V22's reading. Until then V22's. |
| W12 | Next (Q5) | The change to `Lift.lean` itself is a later step, first in its round, and rests on this one's comparison. |

## Theorems

| Id | Statement |
| --- | --- |
| H1 | S1: at most one use of each site on a path, by a decidable check on the term, gives each supply to one run on a path. |
| H2 | S2: independent calls have disjoint supplies, for every fuel, supply, predicate and list. |
| H3 | S3 through `den_congr`: the value depends on the predicate only at the runs. |
| H4 | The obligation of G3 for `List.filter`'s unit, from H1 to H3, naming the unit. |

## Tests

| Id | Test |
| --- | --- |
| T1 | The seven terms of the appendix, and a selection inside a delayed computation. |
| T2 | S5 for each; then one mutation of the emitted body for each form (a discarded binding, a binding exchanged with a delayed one, two reads for two runs, the arms exchanged): each is caught, and the report says by which of S4 and S5. |
| T3 | The refusal's regressions: a discarded argument, a call hidden in a digit, a matcher and a fuel level that run twice, another unit's theorem, a table of operations changed under the same occurrences. |
| T4 | W9 on every unit of the class in the tree; the number compared is printed. |
| T5 | A unit that fails G3 and another check: with the exception granted in the comparison, the other refusal is still the outcome. |

## Acceptance criteria

1. No production module changes; the census is what it was.
2. Axioms: `propext`, `Quot.sound`.
3. The note's section 7 is replaced by the decisions, and the forms by those that were built.

## Out of scope

Any change of what production accepts. `zipWith` beyond W10. `Lift.lean`, `CaseTree.lean`.

## What to report back

`doc/reports/REPORT-V23.md`, and the entry `doc/trace/V23.md`: T4; what is still trusted, against section 5 of the note; whether the switch is ready to be proposed, by the six conditions of its section 6.

## Appendix: the term, its runs and adequacy, as compiled

```lean
/-! typed occurrences with two contexts: results and delayed computations -/
namespace Occ
inductive Ty | list | bool deriving DecidableEq, Repr
abbrev Cx := List Ty
inductive Ix : Cx → Ty → Type
  | here {Γ : Cx} {a : Ty} : Ix (a :: Γ) a
  | there {Γ : Cx} {a b : Ty} : Ix Γ a → Ix (b :: Γ) a
/-- Pure operations over the head: `n` list results to a list. -/
inductive Tm : Cx → Cx → Ty → Type
  | call {Γ Δ : Cx} (d : Nat) : Tm Γ Δ .list
  | ask {Γ Δ : Cx} (d : Nat) : Tm Γ Δ .bool
  | bind {Γ Δ : Cx} {a b : Ty} : Tm Γ Δ a → Tm (a :: Γ) Δ b → Tm Γ Δ b
  | delay {Γ Δ : Cx} {a b : Ty} : Tm Γ Δ a → Tm Γ (a :: Δ) b → Tm Γ Δ b
  | read {Γ Δ : Cx} {a : Ty} : Ix Γ a → Tm Γ Δ a
  | run {Γ Δ : Cx} {a : Ty} : Ix Δ a → Tm Γ Δ a
  | select {Γ Δ : Cx} {b : Ty} : Tm Γ Δ .bool → Tm Γ Δ b → Tm Γ Δ b → Tm Γ Δ b
  | op0 {Γ Δ : Cx} (f : Nat) : Tm Γ Δ .list
  | op1 {Γ Δ : Cx} (f : Nat) : Tm Γ Δ .list → Tm Γ Δ .list
  | op2 {Γ Δ : Cx} (f : Nat) : Tm Γ Δ .list → Tm Γ Δ .list → Tm Γ Δ .list
def Sem (B L : Type) : Ty → Type | .bool => B | .list => L
structure Alg (B L : Type) where
  call : Nat → L
  ask : Nat → B
  sel : B → L → L → L
  selB : B → B → B → B
  f0 : Nat → L
  f1 : Nat → L → L
  f2 : Nat → L → L → L
/-- One environment type for both contexts: a delayed computation is its value for the meaning. -/
def Env (B L : Type) (Γ : Cx) : Type := {a : Ty} → Ix Γ a → Sem B L a
def ext {B L : Type} {Γ : Cx} {a : Ty} (x : Sem B L a) (ρ : Env B L Γ) : Env B L (a :: Γ)
  | _, .here => x
  | _, .there i => ρ i
def den {B L : Type} (A : Alg B L) : {Γ Δ : Cx} → {a : Ty} → Env B L Γ → Env B L Δ → Tm Γ Δ a → Sem B L a
  | _, _, _, _, _, .call d => A.call d
  | _, _, _, _, _, .ask d => A.ask d
  | _, _, _, ρ, δ, .bind c e => den A (ext (den A ρ δ c) ρ) δ e
  | _, _, _, ρ, δ, .delay c e => den A ρ (ext (den A ρ δ c) δ) e
  | _, _, _, ρ, _, .read i => ρ i
  | _, _, _, _, δ, .run i => δ i
  | _, _, .list, ρ, δ, .select c e₁ e₂ => A.sel (den A ρ δ c) (den A ρ δ e₁) (den A ρ δ e₂)
  | _, _, .bool, ρ, δ, .select c e₁ e₂ => A.selB (den A ρ δ c) (den A ρ δ e₁) (den A ρ δ e₂)
  | _, _, _, _, _, .op0 f => A.f0 f
  | _, _, _, ρ, δ, .op1 f x => A.f1 f (den A ρ δ x)
  | _, _, _, ρ, δ, .op2 f x y => A.f2 f (den A ρ δ x) (den A ρ δ y)
/-- One execution: the calls and predicate runs it makes. `path` is the arms taken to reach it, each with the
address of its selection; `addr` is where it runs, through the runs of delayed computations it is inside. -/
structure Run where
  path : List (List Nat × Bool)
  addr : List Nat
  isRec : Bool
  digit : Nat
  deriving DecidableEq, Repr
def Run.under (i : Nat) (r : Run) : Run :=
  { r with path := r.path.map (fun p => (i :: p.1, p.2)), addr := i :: r.addr }
def Run.arm (b : Bool) (r : Run) : Run := { r with path := ([], b) :: r.path }
/-- Two runs that no execution makes together: some selection sends them to different arms. -/
def Run.apart (r s : Run) : Bool := r.path.any fun p => s.path.any fun q => p.1 == q.1 && p.2 != q.2
/-- All runs. A delayed computation has none until it is run, and all of its own each time it is. -/
def runs : {Γ Δ : Cx} → {a : Ty} → List (List Run) → Tm Γ Δ a → List Run
  | _, _, _, _, .call d => [⟨[], [], true, d⟩]
  | _, _, _, _, .ask d => [⟨[], [], false, d⟩]
  | _, _, _, δ, .bind c e => (runs δ c).map (.under 0) ++ (runs δ e).map (.under 1)
  | _, _, _, δ, .delay c e => runs (runs δ c :: δ) e
  | _, _, _, _, .read _ => []
  | _, _, _, δ, .run i => (δ[ixN i]?).getD []
  | _, _, _, δ, .select c e₁ e₂ => (runs δ c).map (.under 0)
      ++ (runs δ e₁).map (fun r => (r.under 1).arm false) ++ (runs δ e₂).map (fun r => (r.under 2).arm true)
  | _, _, _, _, .op0 _ => []
  | _, _, _, δ, .op1 _ x => (runs δ x).map (.under 0)
  | _, _, _, δ, .op2 _ x y => (runs δ x).map (.under 0) ++ (runs δ y).map (.under 1)
where ixN : {Δ : Cx} → {a : Ty} → Ix Δ a → Nat
  | _, _, .here => 0
  | _, _, .there i => ixN i + 1
/-- **Adequacy from the term**: two algebras that agree at the digits written give one meaning. -/
def digits : {Γ Δ : Cx} → {a : Ty} → Tm Γ Δ a → List (Bool × Nat)
  | _, _, _, .call d => [(true, d)]
  | _, _, _, .ask d => [(false, d)]
  | _, _, _, .bind c e | _, _, _, .delay c e => digits c ++ digits e
  | _, _, _, .read _ | _, _, _, .run _ | _, _, _, .op0 _ => []
  | _, _, _, .select c e₁ e₂ => digits c ++ digits e₁ ++ digits e₂
  | _, _, _, .op1 _ x => digits x
  | _, _, _, .op2 _ x y => digits x ++ digits y
theorem den_congr {B L : Type} {A A' : Alg B L} (h0 : A'.sel = A.sel) (h1 : A'.selB = A.selB) (h2 : A'.f0 = A.f0)
    (h3 : A'.f1 = A.f1) (h4 : A'.f2 = A.f2) :
    ∀ {Γ Δ : Cx} {a : Ty} (e : Tm Γ Δ a) (ρ : Env B L Γ) (δ : Env B L Δ),
      (∀ d, (true, d) ∈ digits e → A.call d = A'.call d) → (∀ d, (false, d) ∈ digits e → A.ask d = A'.ask d) →
      den A ρ δ e = den A' ρ δ e := by
  intro Γ Δ a e
  induction e with
  | call d => intro _ _ h _; exact h d (by simp [digits])
  | ask d => intro _ _ _ h; exact h d (by simp [digits])
  | bind c e ih₁ ih₂ | delay c e ih₁ ih₂ =>
    intro ρ δ h h'
    simp only [digits, List.mem_append] at h h'
    simp only [den, ih₁ ρ δ (fun d m => h d (.inl m)) (fun d m => h' d (.inl m))]
    exact ih₂ _ _ (fun d m => h d (.inr m)) (fun d m => h' d (.inr m))
  | read | run => intros; simp only [den]
  | op0 f => intros; simp only [den, h2]
  | op1 f x ih => intro ρ δ h h'; simp only [den, h3, ih ρ δ h h']
  | op2 f x y ih₁ ih₂ =>
    intro ρ δ h h'
    simp only [digits, List.mem_append] at h h'
    simp only [den, h4, ih₁ ρ δ (fun d m => h d (.inl m)) (fun d m => h' d (.inl m)),
      ih₂ ρ δ (fun d m => h d (.inr m)) (fun d m => h' d (.inr m))]
  | @select Γ Δ b c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro ρ δ h h'
    simp only [digits, List.mem_append] at h h'
    have a0 := ih₀ ρ δ (fun d m => h d (.inl (.inl m))) (fun d m => h' d (.inl (.inl m)))
    have a1 := ih₁ ρ δ (fun d m => h d (.inl (.inr m))) (fun d m => h' d (.inl (.inr m)))
    have a2 := ih₂ ρ δ (fun d m => h d (.inr m)) (fun d m => h' d (.inr m))
    cases b <;> simp only [den, h0, h1, a0, a1, a2]
/-- On one path each supply goes to one execution, a call of the recursion and one of the predicate alike. -/
def once (l : List Run) : Bool :=
  (l.zipIdx).all fun p => (l.zipIdx).all fun q =>
    p.2 == q.2 || p.1.apart q.1 || p.1.digit != q.1.digit
/-- `filter`: the recursion bound once, read in each arm. -/
def filt : Tm [] [] .list := .bind (.call 1) (.select (.ask 0) (.read .here) (.op1 0 (.read .here)))
/-- The same with the recursion delayed: one run in each arm, never two together. -/
def filtD : Tm [] [] .list := .delay (.call 1) (.select (.ask 0) (.run .here) (.op1 0 (.run .here)))
/-- A delayed call inside a second delayed computation, which is run twice. -/
def nest : Tm [] [] .list := .delay (.call 1) (.delay (.op1 0 (.run .here)) (.op2 0 (.run .here) (.run .here)))
/-- One result read twice. -/
def twice : Tm [] [] .list := .bind (.call 1) (.op2 0 (.read .here) (.read .here))
/-- Bound and unused: one run. Delayed and unused: none. -/
def unusedB : Tm [] [] .list := .bind (.call 1) (.op0 0)
def unusedD : Tm [] [] .list := .delay (.call 1) (.op0 0)
/-- The recursion and the predicate given one supply. -/
def clash : Tm [] [] .list := .bind (.call 0) (.select (.ask 0) (.read .here) (.op1 0 (.read .here)))
#guard [filt, clash, filtD, nest, twice, unusedB, unusedD].map (fun e => ((runs [] e).length, once (runs [] e)))
  = [(2, true), (2, false), (3, true), (2, false), (1, true), (1, true), (0, true)]
end Occ
```
