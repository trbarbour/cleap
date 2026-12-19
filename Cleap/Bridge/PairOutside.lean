import Cleap.Bridge.PairFrameTests

/-!
# Cleap.Bridge.PairOutside: rules at the outside of a pair (step P9.4)

doc/TASK-P9.md G6, C4, J7. `SourceLevel.pair_of_joint` assumes the program is `mk (A n) (B n)` at
every fuel. Three rules sit above a pair:

* **A choice between two pairs** (`SourceLevel.choice_rule`): the program chooses, at a branch
  root `c`, between two programs, each paired with its side; neither side reads `c`. The witness of
  a side is that side's witness with `c` set to the side (merged by roots, step P9.1).
* **A guarded pair** (`SourceLevel.guard_rule`): a binding guard whose roots are disjoint from the
  guarded program's read set, paired with a source guard. The witnesses of the condition and of the
  pair are merged by roots.
* **A pair cut at small fuel** (`SourceLevel.of_shift`): a program with no value below fuel `k`
  pairs as its shift by `k`; a pair cut at fuel 0 and present from fuel 1 (`cutP_source`).

**C4** (`c4_two`, `c4_distributed_refused`): a choice between `(0, 0)` and `(1, 1)` has two
observations; a target that distributes the choice into the fields, at two choice roots, has four
answers and fails `SourceLevel`, with `(0, 1)` named. Distributed at **one** shared root, the
choice keeps two answers and pairs (`c4_shared_source`).
-/

namespace Cleap.Bridge.PairOutside

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives)
open Cleap.Bridge.PairComplete (rootOf)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnvTests (bitG sem_hole_bitG inst_false inst_true)
open Cleap.Bridge.PairFrameTests (ofRoots_agree inst_fun)

/-! ## Branch roots carry no type code -/

theorem typeCodeOf_branch {S : TypingCtx} {c : List Nat} (hc : S c = some .branch) :
    ∀ (i : ID), rootOf i = c → typeCodeOf S i = none
  | .prog p, h => by
    have hp : p = c := h
    subst hp
    show (match S p with | some (.data s) => some s | _ => none) = none
    rw [hc]
  | .arg t i, h => by
    rw [typeCodeOf_arg, typeCodeOf_branch hc i h]; rfl

/-- Setting a branch root's subtree from any coherent valuation keeps a valuation coherent and
well-typed. -/
theorem merge_branch_ok {S : TypingCtx} {c : List Nat} (hc : S c = some .branch)
    {σ' σ : Valuation} (h' : Coherent σ') (h : OK S σ) : OK S (merge [c] σ' σ) := by
  refine ⟨merge_coherent h' h.1, ?_⟩
  intro i s hs
  unfold merge
  split
  · rename_i hi
    rw [typeCodeOf_branch hc i (List.mem_singleton.mp hi)] at hs; cases hs
  · exact h.2 i s hs

/-- The valuation choosing side `k` at every root. -/
def σside (k : Nat) : Valuation := Valuation.ofRoots fun _ => .app k []

/-! ## G6: a choice between two pairs -/

section Rules

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]

/-- A binary choice at root `c` between two pair terms. -/
def choiceP (c : List Nat) (l r : Prod.L α₁ α₂) : Prod.L α₁ α₂ :=
  .choice (.prog c) [0, 0] fun | 0 => l | 1 => r | _ => .fail

theorem sem_choiceP_side {σ : Valuation} {c : List Nat} {k : Nat} (hk : k < 2)
    (h : σ (.prog c) = .app k []) (l r : Prod.L α₁ α₂) :
    Semantics.sem σ (choiceP c l r) = Semantics.sem σ (if k = 0 then l else r) := by
  show Cleap.Std.ProdJoint.sem σ (choiceP c l r) = Cleap.Std.ProdJoint.sem σ _
  have hch : choose σ (.prog c) [0, 0] = some k := by
    unfold choose; rw [h]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  simp only [choiceP, Cleap.Std.ProdJoint.sem, hch]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl

variable {a b : Ty} [Faithful β₁ a] [Faithful β₂ b]

/-- **G6, a choice between two pairs.** `e₁ ? e₂` pairs with a program that chooses at the branch
root `c` between `L` and `R`, when each side pairs with its program and neither side reads `c`. -/
theorem SourceLevel.choice_rule {S : TypingCtx} {c : List Nat} (hc : S c = some .branch)
    {P L R : Program (Prod.L α₁ α₂)}
    (hP : ∀ n, P n Supply.root = choiceP c (L n Supply.root) (R n Supply.root))
    (KL KR : Nat → Roots) (hL : ∀ n, Reads S (KL n) (L n Supply.root))
    (hR : ∀ n, Reads S (KR n) (R n Supply.root)) (hcL : ∀ n, c ∉ KL n) (hcR : ∀ n, c ∉ KR n)
    {e₁ e₂ : Tm [] (.pair a b)} (h₁ : SourceLevel S e₁ Faithful.enc L)
    (h₂ : SourceLevel S e₂ Faithful.enc R) :
    SourceLevel S (.choice e₁ e₂) Faithful.enc P := by
  intro p
  have side : ∀ (k : Nat), k < 2 → ∀ (Q : Program (Prod.L α₁ α₂)) (K : Nat → Roots),
      (∀ n, Reads S (K n) (Q n Supply.root)) → (∀ n, c ∉ K n) →
      (∀ n σ, σ (.prog c) = .app k [] →
        Semantics.sem σ (P n Supply.root) = Semantics.sem σ (Q n Supply.root)) →
      answers S Q p → answers S P p := by
    intro k _ Q K hQ hcK hsel ⟨n, σ, hco, hw, hv⟩
    let σ' := merge [c] (σside k) σ
    have hσ : OK S σ' := merge_branch_ok hc (Valuation.ofRoots_coherent _) ⟨hco, hw⟩
    have hag : AgreeRoots (K n) σ' σ :=
      merge_right (fun q hq hm => hcK n (by rw [List.mem_singleton.mp hm] at hq; exact hq)) _ _
    have hq : Instance σ' (Q n Supply.root) p := (hQ n).instance ⟨hco, hw⟩ hσ hag.symm hv
    refine ⟨n, σ', hσ.1, hσ.2, ?_⟩
    show Semantics.sem σ' (P n Supply.root) = _
    rw [hsel n σ' (if_pos (List.mem_singleton_self c))]; exact hq
  unfold Obs
  rw [Derives.choice_iff]
  constructor
  · rintro ⟨ht, hd | hd⟩
    · refine side 0 (by decide) L KL hL hcL (fun n σ h => ?_) ((h₁ p).mp ⟨ht, hd⟩)
      rw [hP, sem_choiceP_side (by decide) h]; rfl
    · refine side 1 (by decide) R KR hR hcR (fun n σ h => ?_) ((h₂ p).mp ⟨ht, hd⟩)
      rw [hP, sem_choiceP_side (by decide) h]; rfl
  · rintro ⟨n, σ, hco, hw, hv⟩
    have hv' : Cleap.Std.ProdJoint.sem σ (choiceP c (L n Supply.root) (R n Supply.root)) =
        .value p := by rw [← hP]; exact hv
    simp only [choiceP, Cleap.Std.ProdJoint.sem] at hv'
    split at hv'
    · rename_i k _
      match k, hv' with
      | 0, hv' =>
        have o := (h₁ p).mpr ⟨n, σ, hco, hw, hv'⟩
        exact ⟨o.1, .inl o.2⟩
      | 1, hv' =>
        have o := (h₂ p).mpr ⟨n, σ, hco, hw, hv'⟩
        exact ⟨o.1, .inr o.2⟩
      | _ + 2, hv' => cases hv'
    · cases hv'

/-! ## G6: a guarded pair -/

/-- **G6, a guarded pair.** `ec &> e` pairs with `guard g (bind bs) (Q n)` when `e` pairs with
`Q`, the condition `ec` succeeds exactly when the binding guard holds under some valuation (and
under every valuation where it holds), and the guard's roots `K` are disjoint from `Q`'s read
set. -/
theorem SourceLevel.guard_rule {S : TypingCtx} {P Q : Program (Prod.L α₁ α₂)} {g : ID}
    {bs : KicsLean.Binds} (hP : ∀ n, P n Supply.root = .guard g (.bind bs) (Q n Supply.root))
    (K : Roots) (hK : PairComplete.bsupp K bs) (KQ : Nat → Roots)
    (hQ : ∀ n, Reads S (KQ n) (Q n Supply.root)) (hd : ∀ n p, p ∈ KQ n → p ∉ K)
    {ec : Tm [] .bit} {e : Tm [] (.pair a b)}
    (hcs : ∀ σ, OK S σ → (Constraint.bind bs).holds σ = true → Derives .nil ec .one)
    (hcc : Derives .nil ec .one → ∃ σ, OK S σ ∧ (Constraint.bind bs).holds σ = true)
    (he : SourceLevel S e Faithful.enc Q) : SourceLevel S (.guard ec e) Faithful.enc P := by
  intro p
  unfold Obs
  rw [Derives.guard_iff]
  constructor
  · rintro ⟨ht, hb | ⟨hc, hv⟩⟩
    · have := Faithful.total p; rw [hb] at this; cases this
    obtain ⟨σ₁, h₁, hh⟩ := hcc hc
    obtain ⟨n, σ₂, c₂, w₂, i₂⟩ := (he p).mp ⟨ht, hv⟩
    let σ := merge K σ₁ σ₂
    have hσ : OK S σ := merge_ok h₁ ⟨c₂, w₂⟩
    have hh' : (Constraint.bind bs).holds σ = true := by
      have e : (Constraint.bind bs).holds σ = (Constraint.bind bs).holds σ₁ :=
        satB_agreeR (merge_left K σ₁ σ₂) bs hK
      rw [e]; exact hh
    have iq : Instance σ (Q n Supply.root) p :=
      (hQ n).instance ⟨c₂, w₂⟩ hσ (merge_right (hd n) σ₁ σ₂).symm i₂
    refine ⟨n, σ, hσ.1, hσ.2, ?_⟩
    show Semantics.sem σ (P n Supply.root) = _
    rw [hP]
    show (Constraint.bind bs).gate σ (Semantics.sem σ (Q n Supply.root)) = _
    rw [Constraint.gate_bind, if_pos hh']; exact iq
  · rintro ⟨n, σ, c, w, hv⟩
    have hv' : (Constraint.bind bs).gate σ (Semantics.sem σ (Q n Supply.root)) = .value p := by
      have := hv; unfold Instance at this
      rw [hP] at this; exact this
    rw [Constraint.gate_bind] at hv'
    split at hv'
    · rename_i hh
      have o := (he p).mpr ⟨n, σ, c, w, hv'⟩
      exact ⟨o.1, .inr ⟨hcs σ ⟨c, w⟩ hh, o.2⟩⟩
    · cases hv'

end Rules

/-! ## G6: a pair cut at small fuel -/

/-- A program with no value below fuel `k` has the answers of its shift by `k`. -/
theorem answers_shift {α β : Type} [Semantics α β] {S : TypingCtx} {P : Program α} (k : Nat)
    (hcut : ∀ n, n < k → ∀ σ (v : β), Semantics.sem σ (P n Supply.root) ≠ .value v) (v : β) :
    answers S P v ↔ answers S (fun n s => P (n + k) s) v := by
  constructor
  · rintro ⟨n, σ, c, w, hv⟩
    by_cases hn : n < k
    · exact absurd hv (hcut n hn σ v)
    · refine ⟨n - k, σ, c, w, ?_⟩
      show Semantics.sem σ (P (n - k + k) Supply.root) = _
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt hn)]; exact hv
  · rintro ⟨n, σ, c, w, hv⟩
    exact ⟨n + k, σ, c, w, hv⟩

/-- **G6, a pair cut at small fuel.** -/
theorem SourceLevel.of_shift {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]
    {S : TypingCtx} {P : Program α} (k : Nat)
    (hcut : ∀ n, n < k → ∀ σ (v : β), Semantics.sem σ (P n Supply.root) ≠ .value v)
    {e : Tm [] a} (h : SourceLevel S e Faithful.enc (fun n s => P (n + k) s)) :
    SourceLevel S e Faithful.enc P :=
  fun v => (h v).trans (answers_shift k hcut v).symm

/-! ## Examples -/

open Cleap.Bridge.PairEnvTests (S0 ok_S0)

/-- `(0, 1)` as two constant bits. -/
theorem const_pair_obs (u v : Bool) :
    Obs (.pair .zero .one : Tm [] (.pair .bit .bit)) (.pair (Faithful.enc u) (Faithful.enc v)) ↔
      u = false ∧ v = true := by
  rw [obs_pair_iff]
  constructor
  · rintro ⟨⟨_, du⟩, ⟨_, dv⟩⟩
    have eu := Derives.zero_iff.mp du
    have ev := Derives.one_iff.mp dv
    refine ⟨?_, ?_⟩
    · cases u; rfl; cases eu
    · cases v; cases ev; rfl
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨.zero, .zero⟩, ⟨.one, .one⟩⟩

/-- A pair cut at fuel 0, the constants `(false, true)` from fuel 1. -/
def cutP : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L)
  | 0, _ => .cut
  | _ + 1, _ => .mk .false .true

/-- **G6.** The cut pair pairs with `(0, 1)`. -/
theorem cutP_source : SourceLevel S0 (.pair .zero .one) Faithful.enc cutP := by
  refine SourceLevel.of_shift 1 (fun n hn σ v h => ?_) ?_
  · have hn0 : n = 0 := Nat.lt_one_iff.mp hn
    subst hn0; cases h
  · refine SourceLevel.pair_of_joint (A := fun _ => KicsLean.Bool.L.false)
      (B := fun _ => KicsLean.Bool.L.true) (fun _ => rfl) fun u v => ?_
    rw [const_pair_obs]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, _, ok_S0.1, ok_S0.2, rfl, rfl⟩
    · rintro ⟨_, _, _, _, iu, iv⟩
      exact ⟨inst_false iu, inst_true iv⟩

/-! ## C4: a choice between `(0, 0)` and `(1, 1)` -/

/-- Branch roots `[0]`, `[1]`, `[2]`. -/
def SB : TypingCtx := fun p => if p = [0] ∨ p = [1] ∨ p = [2] then some .branch else none

theorem ok_SB (r : List Nat → GTerm) : OK SB (Valuation.ofRoots r) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  unfold SB at h; split at h <;> cases h

/-- `(0, 0) ? (1, 1)`. -/
def c4Tm : Tm [] (.pair .bit .bit) := .choice (.pair .zero .zero) (.pair .one .one)

/-- A constant pair of bits. -/
def kP (u v : KicsLean.Bool.L) : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) :=
  fun _ _ => .mk u v

/-- C4's program: the choice at root `[0]`, between the two whole pairs. -/
def c4P : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) :=
  fun _ _ => choiceP [0] (.mk .false .false) (.mk .true .true)

theorem reads_const (u v : KicsLean.Bool.L) (hu : BSupp [] u) (hv : BSupp [] v) :
    Reads SB [] (Prod.L.mk u v) :=
  reads_mk (reads_B hu) (reads_B hv)

theorem bit_obs (e : Tm [] .bit) (k : Bool) (he : ∀ v, Derives .nil e v ↔ v ⊑ Faithful.enc k)
    (u : Bool) : Obs e (Faithful.enc u) ↔ u = k := by
  unfold Obs
  rw [he]
  constructor
  · rintro ⟨t, h⟩; exact Faithful.injective (t.le_eq h)
  · rintro rfl; exact ⟨Faithful.total _, Cleap.Source.Le.refl _⟩

theorem const_side (e₁ e₂ : Tm [] .bit) (c d : KicsLean.Bool.L) (k l : Bool)
    (h₁ : ∀ v, Derives .nil e₁ v ↔ v ⊑ Faithful.enc k)
    (h₂ : ∀ v, Derives .nil e₂ v ↔ v ⊑ Faithful.enc l)
    (ic : ∀ σ u, Instance σ c u ↔ u = k) (id : ∀ σ u, Instance σ d u ↔ u = l) :
    SourceLevel SB (.pair e₁ e₂) Faithful.enc (kP c d) := by
  refine SourceLevel.pair_of_joint (A := fun _ => c) (B := fun _ => d) (fun _ => rfl)
    fun u v => ?_
  rw [obs_pair_iff, bit_obs e₁ k h₁, bit_obs e₂ l h₂]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, _, (ok_SB fun _ => .app 0 []).1, (ok_SB fun _ => .app 0 []).2,
      (ic _ _).mpr rfl, (id _ _).mpr rfl⟩
  · rintro ⟨_, σ, _, _, iu, iv⟩
    exact ⟨(ic σ u).mp iu, (id σ v).mp iv⟩

theorem inst_false_iff (σ : Valuation) (u : Bool) : Instance σ KicsLean.Bool.L.false u ↔ u = false :=
  ⟨inst_false, fun h => h ▸ rfl⟩

theorem inst_true_iff (σ : Valuation) (u : Bool) : Instance σ KicsLean.Bool.L.true u ↔ u = true :=
  ⟨inst_true, fun h => h ▸ rfl⟩

/-- **C4, by the choice rule.** -/
theorem c4_source : SourceLevel SB c4Tm Faithful.enc c4P :=
  SourceLevel.choice_rule (c := [0]) rfl (L := kP .false .false) (R := kP .true .true)
    (fun _ => rfl) (fun _ => []) (fun _ => [])
    (fun _ => reads_const _ _ .false .false) (fun _ => reads_const _ _ .true .true)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (const_side _ _ _ _ false false (fun _ => Derives.zero_iff) (fun _ => Derives.zero_iff)
      inst_false_iff inst_false_iff)
    (const_side _ _ _ _ true true (fun _ => Derives.one_iff) (fun _ => Derives.one_iff)
      inst_true_iff inst_true_iff)

theorem one_not_le_zero : ¬ (Val.one ⊑ (Val.zero : Val .bit)) := fun h => nomatch h

theorem zero_not_le_one : ¬ (Val.zero ⊑ (Val.one : Val .bit)) := fun h => nomatch h

theorem c4_obs (u v : Bool) : Obs c4Tm (Faithful.enc (u, v)) ↔ u = v := by
  show Obs c4Tm (.pair (Faithful.enc u) (Faithful.enc v)) ↔ u = v
  unfold c4Tm Obs
  rw [Derives.choice_iff, Derives.pair_pair_iff, Derives.pair_pair_iff, Derives.zero_iff,
    Derives.zero_iff, Derives.one_iff, Derives.one_iff]
  constructor
  · rintro ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · cases u <;> cases v <;> first | rfl | exact absurd h₁ one_not_le_zero |
        exact absurd h₂ one_not_le_zero
    · cases u <;> cases v <;> first | rfl | exact absurd h₁ zero_not_le_one |
        exact absurd h₂ zero_not_le_one
  · rintro rfl
    refine ⟨Total.pair (Faithful.total u) (Faithful.total u), ?_⟩
    cases u
    · exact .inl ⟨.zero, .zero⟩
    · exact .inr ⟨.one, .one⟩

/-- **C4.** Exactly two observations. -/
theorem c4_two (p : Bool × Bool) : answers SB c4P p ↔ p ∈ [(false, false), (true, true)] := by
  obtain ⟨u, v⟩ := p
  rw [← c4_source, c4_obs]
  cases u <;> cases v <;> decide

/-- A bit chosen at root `i`: `false` on the left, `true` on the right. -/
def bitAt (i : List Nat) : KicsLean.Bool.L :=
  .choice (.prog i) [0, 0] fun | 0 => .false | 1 => .true | _ => .fail

/-- The choice distributed into the fields, at two roots `[1]` and `[2]`. -/
def c4D : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) := fun _ _ => .mk (bitAt [1]) (bitAt [2])

/-- **C4, the discriminator.** The distributed target answers `(0, 1)`, which the source does not
observe: it fails `SourceLevel`. -/
theorem c4_distributed_refused : answers SB c4D (false, true) ∧ ¬ Obs c4Tm (Faithful.enc (false, true)) ∧
    ¬ SourceLevel SB c4Tm Faithful.enc c4D := by
  have ha : answers SB c4D (false, true) :=
    ⟨0, Valuation.ofRoots fun p => if p = [1] then .app 0 [] else .app 1 [],
      (ok_SB _).1, (ok_SB _).2, rfl⟩
  have hn : ¬ Obs c4Tm (Faithful.enc (false, true)) := by rw [c4_obs]; decide
  exact ⟨ha, hn, fun h => hn ((h _).mpr ha)⟩

/-- The choice distributed into the fields at **one** shared root. -/
def c4Sh : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) := fun _ _ => .mk (bitAt [0]) (bitAt [0])

theorem bitAt_inst {σ : Valuation} {i : List Nat} {u : Bool} (h : Instance σ (bitAt i) u) :
    σ (.prog i) = bitG u := by
  revert h
  show Bool.L.sem σ (bitAt i) = _ → _
  simp only [bitAt, Bool.L.sem]
  split
  · rename_i k hk
    unfold choose at hk
    split at hk
    · rename_i hs
      cases hk
      revert hs
      cases hσ : σ (.prog i) with
      | app k args =>
        intro hs
        match k, args, hs with
        | 0, [], _ => intro h; cases h; rfl
        | 1, [], _ => intro h; cases h; rfl
        | 0, _ :: _, hs => cases hs
        | 1, _ :: _, hs => cases hs
        | _ + 2, _, hs => cases hs
    · cases hk
  · intro h; cases h

/-- **C4.** At one shared root, the distributed choice keeps the two observations: the fields read
one choice, so the joint relation is the diagonal. -/
theorem c4_shared_source : SourceLevel SB c4Tm Faithful.enc c4Sh := by
  refine SourceLevel.pair_of_joint (A := fun _ => bitAt [0]) (B := fun _ => bitAt [0])
    (fun _ => rfl) fun u v => ?_
  rw [show Val.pair (Faithful.enc u) (Faithful.enc v) = Faithful.enc (u, v) from rfl, c4_obs]
  constructor
  · rintro rfl
    refine ⟨0, Valuation.ofRoots fun _ => bitG u, (ok_SB _).1, (ok_SB _).2, ?_, ?_⟩ <;>
      cases u <;> rfl
  · rintro ⟨_, σ, _, _, iu, iv⟩
    have e := (bitAt_inst iu).symm.trans (bitAt_inst iv)
    cases u <;> cases v <;> first | rfl | cases e

end Cleap.Bridge.PairOutside

/-! ## Axioms (pinned; C6) -/

/-- info: 'Cleap.Bridge.PairOutside.SourceLevel.choice_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.SourceLevel.choice_rule
/-- info: 'Cleap.Bridge.PairOutside.SourceLevel.guard_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.SourceLevel.guard_rule
/-- info: 'Cleap.Bridge.PairOutside.SourceLevel.of_shift' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.SourceLevel.of_shift
/-- info: 'Cleap.Bridge.PairOutside.cutP_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.cutP_source
/-- info: 'Cleap.Bridge.PairOutside.c4_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.c4_two
/-- info: 'Cleap.Bridge.PairOutside.c4_distributed_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.c4_distributed_refused
/-- info: 'Cleap.Bridge.PairOutside.c4_shared_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairOutside.c4_shared_source
