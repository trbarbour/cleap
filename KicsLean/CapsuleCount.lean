import KicsLean.Capsule
import KicsLean.CountDerivations
import KicsLean.Proofs
theorem CleapLibraryModule.KicsLean.CapsuleCount.runtime : True := trivial

/-!
# Counted capsules (steps C2b, C2c)

doc/TASK-C2.md (C2b); doc/TASK-C2c.md; doc/TASK-C5.md; doc/REVIEW-D23-25.md question 2 (accepted:
counts only for ground inner
computations with no variables); doc/REVIEW-39-53.md §5 (the five-row table, the test oracle);
doc/DESIGN.md D24, D33, Q22.

The set-level capsule observes sets (`MemSet`). This module adds **multiplicity** (`size`,
`count`) and an order-independent **fold**, on `CountedBag`, a bag (lists up to permutation)
reached only through a gate:

* **The gate (C2c).** `capsuleCounted P g k budget` needs `g : CountGate P`. A gate is declared
  by the command `count_gate q := h` (`Cleap/Meta/CountGate.lean`) after a check of the
  **source** of `q`: no `free` in `q` or in any tier 1 definition it calls (M3). The kernel
  checks nothing about the source: the gate is a proposition about the compiled program, so it
  is enforced by the command plus an audit of every mention of `CountGate`
  (`#count_gate_audit`, M4). The gate carries `HoleFreeRuns P` (C2b's `VarFree`), necessary but
  not sufficient (`narrow_holeFree`, G1), and the type's law `OpenSteps` (step C6.1), under which
  the search reports each path once. A type without that law has no gate, so no counts.
* **What is counted.** A counted capsule holds one entry per answer of the exhaustive inner
  search, and the search reports each decision path once (D23): the count of a value is the
  number of its derivations (`capsuleCounted_count_derivations`, step C5; the proof is in
  `KicsLean/CountDerivations.lean`). For a program without
  variables, a decision path is a selection of arms of the choices the value demands. This is
  the reading of REVIEW-39-53 §5 ("distinct demanded choice events and their selected arms,
  shared demands counted once"), checked against its table by the tests.
* **Folds.** `fold` takes a proof of right-commutativity, `f (f b x) y = f (f b y) x`, the law
  under which a left fold with a seed ignores order (`perm_foldl`). DESIGN D33's law for a
  binary reduction, commutativity and associativity, is a special case (`rightComm_of`), and
  `reduce` is the corresponding corollary: the two statements agree (TASK-C2, P5).

Theorems:
* coherence with the set level: `count_pos_iff` (a positive count is membership),
  `size_eq_zero_iff` (size zero is emptiness), `forget_capsuleCounted` (forgetting counts gives
  C2a's capsule, so `capsule_mem_iff` and the other C2a laws carry over);
* **stability of the bag across fuel** (`capsuleCounted_stable`, `capsule_stable`): once decided
  at fuel `k`, the capsule is the same bag, counts included, at every larger fuel with the same
  budget. This is stability for the actual schedule (`rounds`), the requirement of
  REVIEW-39-53 §5 (questions 4 and 5).
-/

namespace KicsLean

/-! ## Bags: the carrier of counted results (TASK-C2c M2)

The permutation quotient, moved here from `KicsLean/Capsule.lean` by step C2c. It may reveal
multiplicity (a function such as `length` respects permutation and descends to it), so it is the
carrier of `CountedBag` only; the ordinary capsule result is a `MemSet`. -/

/-- Lists up to permutation. -/
def permSetoid (β : Type) : Setoid (List β) :=
  ⟨List.Perm, ⟨List.Perm.refl, List.Perm.symm, List.Perm.trans⟩⟩

/-- **A finite bag**: a list up to permutation. -/
def Bag (β : Type) : Type := Quotient (permSetoid β)

namespace Bag

variable {β : Type}

def ofList (l : List β) : Bag β := Quotient.mk (permSetoid β) l

theorem perm_any (p : β → Bool) {l₁ l₂ : List β} (h : List.Perm l₁ l₂) : l₁.any p = l₂.any p :=
  MemSet.any_congr p fun _ => h.mem_iff

/-- Permuted lists give the same bag. -/
theorem ofList_perm {l₁ l₂ : List β} (h : List.Perm l₁ l₂) : ofList l₁ = ofList l₂ :=
  Quotient.sound h

/-- **Forget multiplicity** (M2): a bag's set of members. -/
def toMemSet (B : Bag β) : MemSet β :=
  Quotient.lift (s := permSetoid β) MemSet.ofList (fun _ _ h => MemSet.ofList_perm h) B

theorem toMemSet_ofList (l : List β) : (ofList l).toMemSet = MemSet.ofList l := rfl

end Bag

/-! ## Order-independent folds over lists -/

/-- The law under which a left fold ignores order. -/
def RightComm {β γ : Type} (f : γ → β → γ) : Prop := ∀ b x y, f (f b x) y = f (f b y) x

/-- **A right-commutative step folds permuted lists to the same result.** -/
theorem perm_foldl {β γ : Type} (f : γ → β → γ) (hf : RightComm f) {l₁ l₂ : List β}
    (h : List.Perm l₁ l₂) : ∀ b, l₁.foldl f b = l₂.foldl f b := by
  induction h with
  | nil => intro b; rfl
  | cons x _ ih => intro b; exact ih (f b x)
  | swap x y l =>
    intro b
    show l.foldl f (f (f b y) x) = l.foldl f (f (f b x) y)
    rw [hf b y x]
  | trans _ _ ih₁ ih₂ => intro b; exact (ih₁ b).trans (ih₂ b)

/-- **D33's law is a special case**: a commutative, associative operation is right-commutative. -/
theorem rightComm_of {β : Type} (op : β → β → β) (hc : ∀ x y, op x y = op y x)
    (ha : ∀ x y z, op (op x y) z = op x (op y z)) : RightComm op := by
  intro b x y
  rw [ha, hc x y, ← ha]

/-- The step of `count`. -/
def countStep {β : Type} [DecidableEq β] (v : β) (n : Nat) (x : β) : Nat :=
  if x = v then n + 1 else n

theorem countStep_rightComm {β : Type} [DecidableEq β] (v : β) : RightComm (countStep v) := by
  intro b x y
  unfold countStep
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    simp only [hx, hy, ite_false, ite_true]

theorem foldl_countStep_ge {β : Type} [DecidableEq β] (v : β) :
    ∀ (l : List β) (b : Nat), b ≤ l.foldl (countStep v) b
  | [], _ => Nat.le_refl _
  | x :: l, b => by
    show b ≤ l.foldl (countStep v) (countStep v b x)
    rcases Decidable.em (x = v) with hx | hx
    rotate_left
    · have e : countStep v b x = b := ite_eq_right hx
      rw [e]; exact foldl_countStep_ge v l b
    · have e : countStep v b x = b + 1 := ite_eq_left hx
      rw [e]; exact Nat.le_trans (Nat.le_succ b) (foldl_countStep_ge v l (b + 1))

theorem foldl_countStep_lt {β : Type} [DecidableEq β] (v : β) :
    ∀ (l : List β) (b : Nat), b < l.foldl (countStep v) b ↔ v ∈ l
  | [], b => ⟨fun h => absurd h (Nat.lt_irrefl b), fun h => nomatch h⟩
  | x :: l, b => by
    show b < l.foldl (countStep v) (countStep v b x) ↔ v ∈ x :: l
    rcases Decidable.em (x = v) with hx | hx
    rotate_left
    · have e : countStep v b x = b := ite_eq_right hx
      rw [e, foldl_countStep_lt v l b]
      constructor
      · exact List.mem_cons_of_mem x
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
    · have e : countStep v b x = b + 1 := ite_eq_left hx
      rw [e]
      exact ⟨fun _ => hx ▸ List.mem_cons_self,
        fun _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (foldl_countStep_ge v l (b + 1))⟩

theorem foldl_succ_length {β : Type} :
    ∀ (l : List β) (b : Nat), l.foldl (fun n _ => n + 1) b = b + l.length
  | [], b => rfl
  | _ :: l, b => by
    show l.foldl (fun n _ => n + 1) (b + 1) = b + (l.length + 1)
    rw [foldl_succ_length l (b + 1), Nat.add_assoc, Nat.add_comm 1]

/-! ## Counted bags -/

/-- **A counted bag**: a bag whose multiplicity may be observed. The constructor is private: the
only counted bags are those of `capsuleCounted`, which demands a proof that the inner
computation has no variables. -/
structure CountedBag (β : Type) where
  private mk ::
  /-- The underlying bag. -/
  bag : Bag β

namespace CountedBag

variable {β γ : Type}

/-- **An order-independent fold**, given a right-commutative step. -/
def fold (B : CountedBag β) (f : γ → β → γ) (hf : RightComm f) (b : γ) : γ :=
  Quotient.lift (fun l : List β => l.foldl f b) (fun _ _ h => perm_foldl f hf h b) B.bag

/-- A commutative, associative reduction (DESIGN D33), as a corollary of `fold`. -/
def reduce (B : CountedBag β) (op : β → β → β) (hc : ∀ x y, op x y = op y x)
    (ha : ∀ x y z, op (op x y) z = op x (op y z)) (b : β) : β :=
  B.fold op (rightComm_of op hc ha) b

/-- The number of entries. -/
def size (B : CountedBag β) : Nat := B.fold (fun n _ => n + 1) (fun _ _ _ => rfl) 0

/-- The number of entries equal to `v`. -/
def count [DecidableEq β] (v : β) (B : CountedBag β) : Nat :=
  B.fold (countStep v) (countStep_rightComm v) 0

/-- **Forget the counts** (M2): the set of members. -/
def forget (B : CountedBag β) : MemSet β := B.bag.toMemSet

/-- **A positive count is membership.** -/
theorem count_pos_iff [DecidableEq β] (v : β) (B : CountedBag β) :
    0 < B.count v ↔ B.forget.Mem v := by
  unfold count fold forget
  generalize B.bag = b
  induction b using Quotient.ind with
  | _ l => exact foldl_countStep_lt v l 0

/-- **Size zero is emptiness.** -/
theorem size_eq_zero_iff (B : CountedBag β) : B.size = 0 ↔ B.forget.isEmpty = true := by
  unfold size fold forget
  generalize B.bag = b
  induction b using Quotient.ind with
  | _ l =>
    show l.foldl (fun n _ => n + 1) 0 = 0 ↔ (MemSet.ofList l).isEmpty = true
    rw [foldl_succ_length, Nat.zero_add, MemSet.isEmpty_ofList]
    cases l with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons x l => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- Counts are summed by size: `size` is the fold that counts every entry. -/
theorem fold_mk (l : List β) (f : γ → β → γ) (hf : RightComm f) (b : γ) :
    (CountedBag.mk (Bag.ofList l)).fold f hf b = l.foldl f b := rfl

end CountedBag

/-! ## The gate (step C2c, M3–M6)

A counted capsule needs a `CountGate P`. Its constructor is private, so it is made only here and
by the command `count_gate q := h` (`Cleap/Meta/CountGate.lean`), which checks the
**source** of the logic definition `q` (M3: no `free` in `q` or in any tier 1 logic definition
it calls, transitively, used or not) and records the result. That check is done by a trusted
metaprogram, not proved (M4). The gate also carries `HoleFreeRuns P`, the old term-level
condition (C2b's `VarFree`, renamed, M6): necessary, and no longer sufficient, because
narrowing turns a data hole into an ordinary-looking choice (`narrow_holeFree`, G1). -/

/-- Terms built without holes and without guards. A guard only arises from a binding of a hole,
so a computation without holes has none; excluding guards keeps the check local. -/
class HoleFree (α : Type) where
  holeFree : α → Prop

/-- Peano terms without holes or guards. -/
inductive N.L.NoVar : N.L → Prop
  | zero : N.L.NoVar .zero
  | succ {x : N.L} : N.L.NoVar x → N.L.NoVar (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → N.L} :
      (∀ j, N.L.NoVar (alts j)) → N.L.NoVar (.choice i ars alts)
  | fail : N.L.NoVar .fail
  | cut : N.L.NoVar .cut

instance : HoleFree N.L := ⟨N.L.NoVar⟩

/-- Pairs without holes or guards, with components without them. -/
inductive Pair.L.NoVar {α β : Type} [HoleFree α] [HoleFree β] : Pair.L α β → Prop
  | mk {a : α} {b : β} : HoleFree.holeFree a → HoleFree.holeFree b → Pair.L.NoVar (.mk a b)
  | choice {i : ID} {ars : List Nat} {alts : Nat → Pair.L α β} :
      (∀ j, Pair.L.NoVar (alts j)) → Pair.L.NoVar (.choice i ars alts)
  | fail : Pair.L.NoVar .fail
  | cut : Pair.L.NoVar .cut

instance {α β : Type} [HoleFree α] [HoleFree β] : HoleFree (Pair.L α β) := ⟨Pair.L.NoVar⟩

/-- **Every evaluated run is built without holes and guards** (C2b's `VarFree`, renamed by step
C2c, M6). A property of the evaluated term, not of the source: it does **not** mean that the
inner computation has no variables (`narrow_holeFree`). -/
def HoleFreeRuns {α : Type} [ApproxOrder α] [HoleFree α] (P : Refining α) : Prop :=
  ∀ n, HoleFree.holeFree (P.run n Supply.root)

/-- **G1, the target-level counterexample** (doc/REVIEW-55-61.md): narrowing a Boolean hole
with a continuation that returns zero either way leaves a choice with no hole or guard. So a
program with a variable, `let b := free; match b with | true => 0 | false => 0`, has hole-free
runs and two answers. -/
theorem narrow_holeFree (i : ID) : N.L.NoVar (Bool.L.narrow i fun _ => N.L.zero) :=
  .choice fun j => by
    rcases j with _ | _ | j
    · exact .zero
    · exact .zero
    · exact .fail

/-- **The count gate** (M3–M5). The constructor is private, which stops `⟨h⟩` and the name
`CountGate.mk` elsewhere but not the `constructor` tactic, and a gate of one program is a gate
of every program definitionally equal to it. So the seal is the `count_gate` command, after a
source check by a trusted metaprogram (M4), plus `#count_gate_audit`, which lists every other
declaration that mentions `CountGate`. The preferred design (M5, L23) replaces that check by a kernel-checked
provenance invariant once generated programs have a typing context (step P1). -/
structure CountGate {α : Type} [Normalize α] [ApproxOrder α] [HoleFree α] (P : Refining α) : Prop where
  private mk ::
  /-- The necessary term-level condition (M6). -/
  holeFree : HoleFreeRuns P
  /-- The law of the type's probe (step C6.1), for the instance that the search uses. Without it one
  path may be reported twice, so a type without it has no counts. -/
  openSteps : OpenSteps α

/-! ## Ground reading of pairs -/

theorem Pair.L.sem_mk {α β α' β' : Type} [Semantics α α'] [Semantics β β'] (σ : Valuation)
    (a : α) (b : β) :
    Semantics.sem σ (Pair.L.mk a b : Pair.L α β) =
      Sem.seq2 Prod.mk (Semantics.sem σ a) (Semantics.sem σ b) := rfl

/-- Read both components of a pair constructor. -/
def Pair.L.read {α β α' β' : Type} [Semantics α α'] [Semantics β β'] [GroundRead α α']
    [GroundRead β β'] : Pair.L α β → Option (α' × β')
  | .mk a b => match GroundRead.read a, GroundRead.read b with
    | some x, some y => some (x, y)
    | _, _ => none
  | _ => none

instance {α β α' β' : Type} [Semantics α α'] [Semantics β β'] [GroundRead α α']
    [GroundRead β β'] : GroundRead (Pair.L α β) (α' × β') where
  read := Pair.L.read
  sound {t v} h σ := by
    cases t with
    | mk a b =>
      simp only [Pair.L.read] at h
      split at h
      · rename_i x y hx hy
        simp only [Option.some.injEq] at h
        subst h
        show Semantics.sem σ (Pair.L.mk a b : Pair.L α β) = .value (x, y)
        rw [Pair.L.sem_mk, GroundRead.sound hx σ, GroundRead.sound hy σ]
        rfl
      · cases h
    | choice | fail | hole | guard | cut => cases h

/-! ## Counted capsules -/

/-- **A counted capsule**: undecided, or a decided counted bag. -/
inductive CountedCapsule (β : Type) where
  | undecided
  | decided (B : CountedBag β)

/-- Forget the counts. -/
def CountedCapsule.forget {β : Type} : CountedCapsule β → Capsule β
  | .undecided => .undecided
  | .decided B => .decided B.forget

section Counted

variable {α β : Type} [Normalize α] [ApproxOrder α] [Semantics α β] [GroundRead α β]
  [HoleFree α]

/-- **The counted capsule of a closed inner query without variables**: the bag of the ground
answers of an exhaustive run (`groundAnswers`, one entry per reported answer). The gate `_g` is
not inspected. A gate is declared only by `count_gate`, after the source check; any other
mention of `CountGate` in the package is reported by `#count_gate_audit` (M4). -/
def capsuleCounted (P : Refining α) (_g : CountGate P) (k : Nat) (budget : Nat := defaultBudget) :
    CountedCapsule β :=
  match groundAnswers P k budget with
  | some vs => .decided ⟨Bag.ofList vs⟩
  | none => .undecided

/-- **Q3: forgetting counts commutes with evaluation**: it gives the set-level capsule at the
same fuel and budget, so every set-level law carries over. -/
theorem forget_capsuleCounted (P : Refining α) (g : CountGate P) (k budget : Nat) :
    (capsuleCounted (β := β) P g k budget).forget = capsule P k budget := by
  unfold capsuleCounted capsule
  cases groundAnswers (β := β) P k budget <;> rfl

theorem capsuleCounted_decided {P : Refining α} {g : CountGate P} {k budget : Nat}
    {B : CountedBag β} (hB : capsuleCounted P g k budget = .decided B) :
    capsule P k budget = .decided B.forget := by
  rw [← forget_capsuleCounted P g k budget, hB]
  rfl

/-- The counts of a decided counted capsule are those of the ground answer list. -/
theorem capsuleCounted_count [DecidableEq β] {P : Refining α} {g : CountGate P} {k budget : Nat}
    {B : CountedBag β} {vs : List β} (hB : capsuleCounted P g k budget = .decided B)
    (hv : groundAnswers P k budget = some vs) (v : β) :
    B.count v = vs.foldl (countStep v) 0 := by
  unfold capsuleCounted at hB
  rw [hv] at hB
  cases hB
  rfl

end Counted

/-! ## What is counted (step C5)

The count of a value is the number of its derivations. The proof is in
`KicsLean/CountDerivations.lean`; these are its statements for a counted capsule. They take a gate,
so they are here, where `#count_gate_audit` allows it. -/

section Derivations

variable {α β : Type} [Normalize α] [ApproxOrder α] [Semantics α β] [GroundRead α β]
  [HoleFree α] [LawfulProbe α] [DecidableEq β]

omit [Normalize α] [ApproxOrder α] [Semantics α β] [GroundRead α β] [HoleFree α]
  [LawfulProbe α] in
/-- The step of `CountedBag.count` counts as `List.count` does. -/
theorem foldl_countStep_eq (v : β) : ∀ (l : List β) (b : Nat),
    l.foldl (countStep v) b = b + l.count v
  | [], _ => rfl
  | x :: l, b => by
    show l.foldl (countStep v) (countStep v b x) = _
    rw [foldl_countStep_eq v l]
    rcases Decidable.em (x = v) with h | h
    · rw [countStep, ite_eq_left h, h, List.count_cons_self]; omega
    · rw [countStep, ite_eq_right h, List.count_cons_of_ne h]

omit [DecidableEq β] in
/-- **The size of a counted capsule is the number of all derivations.** -/
theorem capsuleCounted_size_derivations {P : Refining α} {g : CountGate P} {k budget : Nat}
    {B : CountedBag β} (hB : capsuleCounted P g k budget = .decided B) {m : Nat} (hkm : k ≤ m)
    {l : List (Answer α)} (hl : Enumerates (HasDerivation (P.run m Supply.root)) l) :
    B.size = l.length := by
  have := g.openSteps
  cases hv : groundAnswers (β := β) P k budget with
  | none => unfold capsuleCounted at hB; rw [hv] at hB; cases hB
  | some vs =>
    rw [← groundAnswers_length_derivations P hkm hv hl]
    unfold capsuleCounted at hB
    rw [hv] at hB
    cases hB
    exact (foldl_succ_length vs 0).trans (Nat.zero_add _)

/-- **C5.3: a count is the number of derivations.** The count of `v` in a decided counted capsule
is the length of any list that has each derivation of `v` once, at every fuel `m` from the
capsule's own on. `derivationsOf P k budget v` is such a list
(`capsuleCounted_derivationsOf`). -/
theorem capsuleCounted_count_derivations {P : Refining α} {g : CountGate P} {k budget : Nat}
    {B : CountedBag β} (hB : capsuleCounted P g k budget = .decided B) {m : Nat} (hkm : k ≤ m)
    (v : β) {l : List (Answer α)}
    (hl : Enumerates (DerivationOf (P.run m Supply.root) v) l) : B.count v = l.length := by
  have := g.openSteps
  cases hv : groundAnswers (β := β) P k budget with
  | none => unfold capsuleCounted at hB; rw [hv] at hB; cases hB
  | some vs =>
    rw [capsuleCounted_count hB hv v, foldl_countStep_eq, Nat.zero_add]
    exact groundAnswers_count_derivations P hkm hv v hl

/-- **C5.3, with the list**: the derivations of `v` that the search reported are all of them, each
once, and the count is their number. -/
theorem capsuleCounted_derivationsOf {P : Refining α} {g : CountGate P} {k budget : Nat}
    {B : CountedBag β} (hB : capsuleCounted P g k budget = .decided B) {m : Nat} (hkm : k ≤ m)
    (v : β) :
    Enumerates (DerivationOf (P.run m Supply.root) v) (derivationsOf P k budget v) ∧
      B.count v = (derivationsOf P k budget v).length := by
  have := g.openSteps
  have hex : (P.search k budget).flags.exhaustive = true :=
    (capsule_decided (capsuleCounted_decided hB)).1
  have h := derivationsOf_enumerates P hkm hex v
  exact ⟨h, capsuleCounted_count_derivations hB hkm v h⟩

end Derivations

/-! ## Stability across fuel -/

section Stable

variable {α : Type} [Normalize α]

/-- A finished run is not changed by later rounds. -/
theorem searchRounds_append (P : Program α) (budget : Nat) :
    ∀ (ns rest : List Nat) (acc : SearchResult α), ns ≠ [] →
      (searchRounds true P budget ns acc).flags.exhaustive = true →
      searchRounds true P budget (ns ++ rest) acc = searchRounds true P budget ns acc
  | [], _, _, h, _ => absurd rfl h
  | n :: ns, rest, acc, _, he => by
    simp only [List.cons_append, searchRounds, Bool.true_and] at he ⊢
    split
    · rfl
    · rename_i hn
      cases ns with
      | nil =>
        simp only [searchRounds] at he
        rw [ite_eq_right hn] at he
        exact absurd he hn
      | cons n' ns' =>
        rw [ite_eq_right hn] at he
        exact searchRounds_append P budget (n' :: ns') rest _ (List.cons_ne_nil _ _) he

/-- A run that finishes at its last round `n` gives the same answers and flags when `n` is
replaced by a round `n'` with the same result. -/
theorem searchRounds_last (P : Program α) (budget : Nat) {n n' : Nat}
    (hn : (searchAt P n budget).flags.exhaustive = true →
      searchAt P n' budget = searchAt P n budget) :
    ∀ (ps ys : List Nat) (acc : SearchResult α),
      (searchRounds true P budget (ps ++ [n]) acc).flags.exhaustive = true →
      (searchRounds true P budget (ps ++ n' :: ys) acc).answers =
          (searchRounds true P budget (ps ++ [n]) acc).answers ∧
        (searchRounds true P budget (ps ++ n' :: ys) acc).flags =
          (searchRounds true P budget (ps ++ [n]) acc).flags
  | [], ys, acc, he => by
    simp only [List.nil_append, searchRounds, Bool.true_and] at he ⊢
    have hex : (searchAt P n budget).flags.exhaustive = true := by
      split at he <;> exact he
    rw [hn hex, ite_eq_left hex, ite_eq_left hex]
    exact ⟨rfl, rfl⟩
  | p :: ps, ys, acc, he => by
    simp only [List.cons_append, searchRounds, Bool.true_and] at he ⊢
    split
    · exact ⟨rfl, rfl⟩
    · rename_i hp
      rw [ite_eq_right hp] at he
      exact searchRounds_last P budget hn ps ys _ he

theorem log2_mono {k k' : Nat} (hk0 : k ≠ 0) (hk : k ≤ k') : k.log2 ≤ k'.log2 := by
  rcases Nat.lt_or_ge k'.log2 k.log2 with h | h
  · have h1 : 2 ^ (k'.log2 + 1) ≤ 2 ^ k.log2 := Nat.pow_le_pow_right (by decide) h
    have h2 := Nat.log2_self_le hk0
    have h3 : k' < 2 ^ (k'.log2 + 1) := Nat.lt_log2_self
    exact absurd (Nat.lt_of_lt_of_le h3 (Nat.le_trans h1 (Nat.le_trans h2 hk))) (Nat.lt_irrefl _)
  · exact h

/-- The powers of two that `rounds k` starts with. -/
def powers (k : Nat) : List Nat := (List.range (Nat.log2 k + 1)).map (2 ^ ·)

theorem rounds_pos {k : Nat} (hk : k ≠ 0) :
    rounds k = if (powers k).contains k then powers k else powers k ++ [k] := by
  unfold rounds powers
  rw [ite_eq_right hk]

theorem powers_prefix {k k' : Nat} (hk0 : k ≠ 0) (hk : k ≤ k') :
    ∃ d, powers k' = powers k ++ (List.range d).map (fun i => 2 ^ (k.log2 + 1 + i)) := by
  refine ⟨k'.log2 - k.log2, ?_⟩
  have hl := log2_mono hk0 hk
  unfold powers
  have : k'.log2 + 1 = (k.log2 + 1) + (k'.log2 - k.log2) := by omega
  rw [this, List.range_add, List.map_append, List.map_map]
  rfl

theorem mem_powers {k v : Nat} (h : v ∈ powers k) : v ≤ 2 ^ k.log2 := by
  unfold powers at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (List.mem_range.mp hi))

/-- **How the schedule grows with fuel**: either `rounds k` is a prefix of `rounds k'`, or the
two share all but the last round of `rounds k`, which is `k`, and `rounds k'` has a round of at
least `k` in its place. -/
theorem rounds_extend {k k' : Nat} (hk : k ≤ k') :
    (∃ rest, rounds k' = rounds k ++ rest) ∨
      (∃ ps m rest, rounds k = ps ++ [k] ∧ rounds k' = ps ++ m :: rest ∧ k ≤ m) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · right
    cases h : rounds k' with
    | nil => exact absurd h (rounds_ne_nil k')
    | cons m rest => exact ⟨[], m, rest, rfl, rfl, Nat.zero_le m⟩
  · have hk0 : k ≠ 0 := Nat.ne_of_gt hpos
    have hk0' : k' ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos hk)
    obtain ⟨d, hd⟩ := powers_prefix hk0 hk
    rw [rounds_pos hk0, rounds_pos hk0']
    cases hc : (powers k).contains k with
    | true =>
      left
      cases hc' : (powers k').contains k' with
      | true => exact ⟨_, hd⟩
      | false => exact ⟨_, by rw [hd, List.append_assoc]; rfl⟩
    | false =>
      right
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : 2 ^ k.log2 < k := by
        rcases Nat.lt_or_ge (2 ^ k.log2) k with h | h
        · exact h
        · have he : 2 ^ k.log2 = k := Nat.le_antisymm (Nat.log2_self_le hk0) h
          have hm : k ∈ powers k := by
            unfold powers
            exact List.mem_map.mpr ⟨k.log2, List.mem_range.mpr (Nat.lt_succ_self _), he⟩
          rw [List.contains_iff_mem.mpr hm] at hc
          cases hc
      cases d with
      | zero =>
        have hp : powers k' = powers k := by rw [hd]; exact List.append_nil _
        cases hc' : (powers k').contains k' with
        | true =>
          have hm' : k' ∈ powers k := hp ▸ List.contains_iff_mem.mp hc'
          have hm := mem_powers hm'
          exact absurd (Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le hlt hk)) (Nat.lt_irrefl _)
        | false => exact ⟨powers k, k', [], rfl, by simp only [Bool.false_eq_true, ↓reduceIte, hp], hk⟩
      | succ d =>
        have hd' : powers k' = powers k ++ 2 ^ (k.log2 + 1) ::
            (List.range d).map (fun i => 2 ^ (k.log2 + 1 + (i + 1))) := by
          rw [hd, List.range_succ_eq_map, List.map_cons, List.map_map]
          rfl
        have hm : k ≤ 2 ^ (k.log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
        cases hc' : (powers k').contains k' with
        | true => exact ⟨powers k, _, _, rfl, by rw [ite_eq_left rfl]; exact hd', hm⟩
        | false =>
          exact ⟨powers k, _, _, rfl, by
            rw [ite_eq_right (by simp only [Bool.false_eq_true, not_false_eq_true]), hd',
              List.append_assoc]; rfl, hm⟩

/-- **The search is stable across fuel**: once a run of the actual schedule is exhaustive at
fuel `k`, every larger fuel reports the same answers, in the same order, with the same flags. -/
theorem Refining.search_stable [ApproxOrder α] [LawfulProbe α] (P : Refining α) {k k' : Nat}
    (budget : Nat) (hk : k ≤ k') (he : (P.search k budget).flags.exhaustive = true) :
    (P.search k' budget).answers = (P.search k budget).answers ∧
      (P.search k' budget).flags = (P.search k budget).flags := by
  unfold Refining.search at he ⊢
  rcases rounds_extend hk with ⟨rest, h⟩ | ⟨ps, m, rest, h1, h2, hm⟩
  · rw [h, searchRounds_append P.run budget _ rest _ (rounds_ne_nil k) he]
    exact ⟨rfl, rfl⟩
  · rw [h1] at he ⊢
    rw [h2]
    refine searchRounds_last P.run budget (fun hx => ?_) ps rest _ he
    apply Refining.searchAt_stable P budget hm
    cases hn : (searchAt P.run k budget).flags.narrowingCut with
    | false => rfl
    | true =>
      simp only [Flags.exhaustive, hn, Bool.not_true, Bool.false_and] at hx
      cases hx

end Stable

section CapsuleStable

variable {α β : Type} [Normalize α] [ApproxOrder α] [LawfulProbe α] [Semantics α β]
  [GroundRead α β]

/-- **The ground answers are stable across fuel** (same budget). -/
theorem groundAnswers_stable (P : Refining α) {k k' budget : Nat} (hk : k ≤ k') {vs : List β}
    (h : groundAnswers P k budget = some vs) : groundAnswers P k' budget = some vs := by
  have hex := (groundAnswers_some h).1
  obtain ⟨ha, hf⟩ := Refining.search_stable P budget hk hex
  rw [← h]
  simp only [groundAnswers, ha, hf]

/-- **A decided capsule stays decided, with the same set, at every larger fuel** (same budget). -/
theorem capsule_stable (P : Refining α) {k k' budget : Nat} (hk : k ≤ k') {B : MemSet β}
    (h : capsule P k budget = .decided B) : capsule P k' budget = .decided B := by
  unfold capsule at h ⊢
  split at h
  · rename_i vs hvs
    rw [groundAnswers_stable P hk hvs]
    exact h
  · cases h

/-- **Q4: counts are stable across fuel**: a decided counted capsule is the same counted bag at
every larger fuel (same budget). -/
theorem capsuleCounted_stable [HoleFree α] (P : Refining α) (g : CountGate P) {k k' budget : Nat}
    (hk : k ≤ k') {B : CountedBag β} (h : capsuleCounted P g k budget = .decided B) :
    capsuleCounted P g k' budget = .decided B := by
  unfold capsuleCounted at h ⊢
  split at h
  · rename_i vs hvs
    rw [groundAnswers_stable P hk hvs]
    exact h
  · cases h

end CapsuleStable

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.capsuleCounted_count_derivations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsuleCounted_count_derivations
/-- info: 'KicsLean.capsuleCounted_derivationsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsuleCounted_derivationsOf
/-- info: 'KicsLean.capsuleCounted_size_derivations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsuleCounted_size_derivations
/-- info: 'KicsLean.capsuleCounted_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsuleCounted_stable
/-- info: 'KicsLean.CountedBag.count_pos_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CountedBag.count_pos_iff
/-- info: 'KicsLean.CountedBag.size_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CountedBag.size_eq_zero_iff
/-- info: 'KicsLean.forget_capsuleCounted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forget_capsuleCounted
/-- info: 'KicsLean.capsule_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_stable
/-- info: 'KicsLean.narrow_holeFree' does not depend on any axioms -/
#guard_msgs in #print axioms narrow_holeFree
/-- info: 'KicsLean.capsuleCounted' does not depend on any axioms -/
#guard_msgs in #print axioms capsuleCounted

end KicsLean
