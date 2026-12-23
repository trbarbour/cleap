import Cleap.Bridge.PairSourceLemma
import Cleap.Bridge.PairComplete
import KicsLean.OpenAnswer
import Cleap.Std.Peano
import Cleap.Std.Ground
import KicsLean.Numerals
library_module bridge

/-!
# Cleap.Bridge.PairFrame: read sets, locality, merging by roots, and `Glue` (steps P9.1, P9.2)

doc/TASK-P9.md G1–G3, J1–J4; doc/DESIGN.md D34, D41, Q24. Step P7 proved `SourceLevel` for pairs
from a hypothesis `Glue` (`Cleap.Bridge.PairSourceLemma`). This module says when `Glue` holds, and
what it is not.

* **G1** (`glue_const`): `Glue` holds between a field and itself whenever the field's value is
  determined, whatever it reads. So `Glue` is a property of the answer relation, not a proof that
  two fields share nothing (`glue_shared_bit`).
* **Read sets** (J2): a field's meaning **reads** the roots `K` (`Reads S K a`) when two coherent,
  well-typed valuations that agree on every ID under a root of `K` (`AgreeRoots K`) give it the
  same meaning. A root counts with its whole subtree of argument holes: two projections of one root
  are one read (J4). For the lifted numbers and bits the read set is a support (`Supp`, `BSupp`):
  holes, choices, and the IDs and alias targets of guards (**G2**, `reads_N`, `reads_B`).
* **Merging by roots** (J3, **G2**): `merge K σ₁ σ₂` takes each root's whole subtree from `σ₁`
  when the root is in `K`, else from `σ₂`. Membership is decidable; the merge is coherent and
  well-typed whenever both are, because no child is separated from its parent. On valuations built
  from root assignments it is the valuation of the merged root assignment (`merge_val`).
* **Raising fuel** (J1): `Mono S A`, preservation of a successful value at each original
  valuation. Both witnesses are raised to the larger fuel under their own valuations, and only
  then merged.
* **G3** (`MergeOn.of_reads`, `glue_of_disjoint`): two fields whose read sets overlap only on
  roots where the two valuations agree (J4) merge; with disjoint read sets that is `Glue`.
-/

namespace Cleap.Bridge.PairFrame

open KicsLean
open Cleap.Bridge.PairComplete (rootOf Supp csupp bsupp dsupp tsupp)
open Cleap.Bridge.PairSourceLemma (Glue)

/-- Finite sets of roots, as lists of root paths: membership is decidable (J3). -/
abbrev Roots := List (List Nat)

/-! ## Agreement on roots -/

/-- `σ₁` and `σ₂` agree on every ID whose root is in `K`: on each root of `K` with its whole
subtree of argument holes. -/
def AgreeRoots (K : Roots) (σ₁ σ₂ : Valuation) : Prop := ∀ i, rootOf i ∈ K → σ₁ i = σ₂ i

namespace AgreeRoots

theorem refl (K : Roots) (σ : Valuation) : AgreeRoots K σ σ := fun _ _ => rfl

theorem symm {K : Roots} {σ₁ σ₂ : Valuation} (h : AgreeRoots K σ₁ σ₂) : AgreeRoots K σ₂ σ₁ :=
  fun i hi => (h i hi).symm

theorem trans {K : Roots} {σ₁ σ₂ σ₃ : Valuation} (h₁ : AgreeRoots K σ₁ σ₂)
    (h₂ : AgreeRoots K σ₂ σ₃) : AgreeRoots K σ₁ σ₃ :=
  fun i hi => (h₁ i hi).trans (h₂ i hi)

theorem mono {K L : Roots} {σ₁ σ₂ : Valuation} (hs : ∀ p, p ∈ L → p ∈ K)
    (h : AgreeRoots K σ₁ σ₂) : AgreeRoots L σ₁ σ₂ :=
  fun i hi => h i (hs _ hi)

theorem nil (σ₁ σ₂ : Valuation) : AgreeRoots [] σ₁ σ₂ := fun _ hi => nomatch hi

end AgreeRoots

/-- Coherent and well-typed in `S`: the valuations `answers` ranges over. -/
def OK (S : TypingCtx) (σ : Valuation) : Prop := Coherent σ ∧ WellTypedValuation S σ

/-! ## Read sets (J2) -/

/-- **J2.** `a` reads only the roots `K`: its meaning is the same under two coherent, well-typed
valuations that agree on `K`. -/
def Reads {α β : Type} [Semantics α β] (S : TypingCtx) (K : Roots) (a : α) : Prop :=
  ∀ σ₁ σ₂, OK S σ₁ → OK S σ₂ → AgreeRoots K σ₁ σ₂ → Semantics.sem σ₁ a = Semantics.sem σ₂ a

theorem Reads.mono {α β : Type} [Semantics α β] {S : TypingCtx} {K L : Roots} {a : α}
    (hs : ∀ p, p ∈ K → p ∈ L) (h : Reads S K a) : Reads S L a :=
  fun σ₁ σ₂ h₁ h₂ ha => h σ₁ σ₂ h₁ h₂ (ha.mono hs)

theorem Reads.instance {α β : Type} [Semantics α β] {S : TypingCtx} {K : Roots} {a : α}
    (h : Reads S K a) {σ₁ σ₂ : Valuation} (h₁ : OK S σ₁) (h₂ : OK S σ₂) (ha : AgreeRoots K σ₁ σ₂)
    {u : β} (hu : Instance σ₁ a u) : Instance σ₂ a u := by
  unfold Instance at *
  rw [← h σ₁ σ₂ h₁ h₂ ha]; exact hu

/-! ## G2: locality of the lifted numbers and bits -/

section Locality

variable {K : Roots} {σ₁ σ₂ : Valuation}

theorem choose_agreeR (h : AgreeRoots K σ₁ σ₂) {i : ID} (hi : rootOf i ∈ K) (ars : List Nat) :
    choose σ₁ i ars = choose σ₂ i ars := by
  unfold choose; rw [h i hi]

theorem satB_agreeR (h : AgreeRoots K σ₁ σ₂) :
    ∀ (bs : KicsLean.Binds), bsupp K bs → KicsLean.satB σ₁ bs = KicsLean.satB σ₂ bs
  | [], _ => rfl
  | (i, d) :: bs, ⟨hi, hd, h3⟩ => by
    have hd' : d.holds σ₁ i = d.holds σ₂ i := by
      cases d with
      | ctor k a =>
        show (σ₁ i).ctorIs k a = (σ₂ i).ctorIs k a
        rw [h i hi]
      | alias j =>
        show decide (σ₁ i = σ₁ j) = decide (σ₂ i = σ₂ j)
        rw [h i hi, h j hd]
    show (d.holds σ₁ i && KicsLean.satB σ₁ bs) = (d.holds σ₂ i && KicsLean.satB σ₂ bs)
    rw [hd', satB_agreeR h bs h3]

/-- A guard whose constraint reads only `K` gates alike under valuations agreeing on `K` (an atom
gate cuts under every valuation). -/
theorem gate_agreeR {γ : Type} (h : AgreeRoots K σ₁ σ₂) {c : KicsLean.Constraint} (hc : csupp K c)
    (s : Sem γ) : c.gate σ₁ s = c.gate σ₂ s := by
  cases c with
  | bind bs =>
    rw [Constraint.gate_bind, Constraint.gate_bind]
    have e : (Constraint.bind bs).holds σ₁ = (Constraint.bind bs).holds σ₂ := satB_agreeR h bs hc
    rw [e]
  | atom a => rfl

/-- **G2, numbers.** A number term supported by `K` has the same meaning under valuations that
agree on `K`; no coherence is needed. -/
theorem sem_agree_N (h : AgreeRoots K σ₁ σ₂) :
    ∀ {t : KicsLean.N.L}, Supp K t → N.L.sem σ₁ t = N.L.sem σ₂ t
  | _, .zero => rfl
  | _, .succ hx => by simp only [N.L.sem]; rw [sem_agree_N h hx]
  | .choice i ars alts, .choice hi ha => by
    simp only [N.L.sem]
    rw [choose_agreeR h hi ars]
    cases choose σ₂ i ars with
    | none => rfl
    | some k => exact sem_agree_N h (ha k)
  | _, .fail => rfl
  | .hole i, .hole hi => by simp only [N.L.sem]; rw [h i hi]
  | .guard _ c _, .guard hc hx => by
    simp only [N.L.sem]
    rw [sem_agree_N h hx, gate_agreeR h hc]
  | _, .cut => rfl

/-- The roots a Boolean term reads: as `Supp` for numbers. -/
inductive BSupp (K : Roots) : KicsLean.Bool.L → Prop
  | false : BSupp K .false
  | true : BSupp K .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.Bool.L} :
      rootOf i ∈ K → (∀ k, BSupp K (alts k)) → BSupp K (.choice i ars alts)
  | fail : BSupp K .fail
  | hole {i : ID} : rootOf i ∈ K → BSupp K (.hole i)
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.Bool.L} :
      csupp K c → BSupp K x → BSupp K (.guard g c x)
  | cut : BSupp K .cut

/-- **G2, bits.** -/
theorem sem_agree_B (h : AgreeRoots K σ₁ σ₂) :
    ∀ {t : KicsLean.Bool.L}, BSupp K t → Bool.L.sem σ₁ t = Bool.L.sem σ₂ t
  | _, .false => rfl
  | _, .true => rfl
  | .choice i ars alts, .choice hi ha => by
    simp only [Bool.L.sem]
    rw [choose_agreeR h hi ars]
    cases choose σ₂ i ars with
    | none => rfl
    | some k => exact sem_agree_B h (ha k)
  | _, .fail => rfl
  | .hole i, .hole hi => by simp only [Bool.L.sem]; rw [h i hi]
  | .guard _ c _, .guard hc hx => by
    simp only [Bool.L.sem]
    rw [sem_agree_B h hx, gate_agreeR h hc]
  | _, .cut => rfl

end Locality

/-- **G2.** A supported number term reads its support. -/
theorem reads_N {S : TypingCtx} {K : Roots} {t : KicsLean.N.L} (h : Supp K t) : Reads S K t :=
  fun _ _ _ _ ha => sem_agree_N ha h

/-- **G2.** A supported bit term reads its support. -/
theorem reads_B {S : TypingCtx} {K : Roots} {t : KicsLean.Bool.L} (h : BSupp K t) : Reads S K t :=
  fun _ _ _ _ ha => sem_agree_B ha h

/-- The generated Peano numbers read what their reference terms read. -/
theorem reads_TN {S : TypingCtx} {K : Roots} {t : Cleap.Std.N.L} (h : Supp K t.toRef) :
    Reads S K t := fun σ₁ σ₂ _ _ ha => by
  show (N.L.sem σ₁ t.toRef).map _ = (N.L.sem σ₂ t.toRef).map _
  rw [sem_agree_N ha h]

/-- A pair term `mk a b` reads what its fields read: its meaning is both fields' under one
valuation. -/
theorem reads_mk {α β α' β' : Type} [Semantics α α'] [Semantics β β'] {S : TypingCtx}
    {K : Roots} {a : α} {b : β} (ha : Reads S K a) (hb : Reads S K b) :
    Reads S K (Prod.L.mk a b) := fun σ₁ σ₂ h₁ h₂ hag => by
  show Sem.seq2 Prod.mk (Semantics.sem σ₁ a) (Semantics.sem σ₁ b) =
    Sem.seq2 Prod.mk (Semantics.sem σ₂ a) (Semantics.sem σ₂ b)
  rw [ha σ₁ σ₂ h₁ h₂ hag, hb σ₁ σ₂ h₁ h₂ hag]

/-! ## J3: merging by roots -/

/-- **J3.** Each root's whole subtree from `σ₁` when the root is in `K`, else from `σ₂`. -/
def merge (K : Roots) (σ₁ σ₂ : Valuation) : Valuation :=
  fun i => if rootOf i ∈ K then σ₁ i else σ₂ i

theorem merge_left (K : Roots) (σ₁ σ₂ : Valuation) : AgreeRoots K (merge K σ₁ σ₂) σ₁ :=
  fun _ hi => ite_eq_left hi

theorem merge_right {K L : Roots} (hd : ∀ p, p ∈ L → p ∉ K) (σ₁ σ₂ : Valuation) :
    AgreeRoots L (merge K σ₁ σ₂) σ₂ :=
  fun _ hi => ite_eq_right (hd _ hi)

/-- An argument hole has its parent's root, so the merge never separates a child from its
parent. -/
theorem rootOf_arg (t : Nat) (i : ID) : rootOf (.arg t i) = rootOf i := rfl

theorem merge_coherent {K : Roots} {σ₁ σ₂ : Valuation} (h₁ : Coherent σ₁) (h₂ : Coherent σ₂) :
    Coherent (merge K σ₁ σ₂) := by
  intro i t ht
  by_cases hi : rootOf i ∈ K
  · have e : merge K σ₁ σ₂ i = σ₁ i := ite_eq_left hi
    have e' : merge K σ₁ σ₂ (.arg t i) = σ₁ (.arg t i) := ite_eq_left (by rw [rootOf_arg]; exact hi)
    simp only [e] at ht ⊢
    rw [e']; exact h₁ i t ht
  · have e : merge K σ₁ σ₂ i = σ₂ i := ite_eq_right hi
    have e' : merge K σ₁ σ₂ (.arg t i) = σ₂ (.arg t i) := ite_eq_right (by rw [rootOf_arg]; exact hi)
    simp only [e] at ht ⊢
    rw [e']; exact h₂ i t ht

theorem merge_wellTyped {S : TypingCtx} {K : Roots} {σ₁ σ₂ : Valuation}
    (h₁ : WellTypedValuation S σ₁) (h₂ : WellTypedValuation S σ₂) :
    WellTypedValuation S (merge K σ₁ σ₂) := by
  intro i s hs
  unfold merge
  split
  · exact h₁ i s hs
  · exact h₂ i s hs

/-- **J3.** The merge of two coherent, well-typed valuations is coherent and well-typed. -/
theorem merge_ok {S : TypingCtx} {K : Roots} {σ₁ σ₂ : Valuation} (h₁ : OK S σ₁) (h₂ : OK S σ₂) :
    OK S (merge K σ₁ σ₂) :=
  ⟨merge_coherent h₁.1 h₂.1, merge_wellTyped h₁.2 h₂.2⟩

open Cleap.Std (val) in
/-- **J3.** On valuations built from root assignments, the merge is the valuation of the merged
root assignment: descendants are rebuilt coherently from the roots. -/
theorem merge_val (K : Roots) (r₁ r₂ : List Nat → GTerm) :
    merge K (val r₁) (val r₂) = val (fun p => if p ∈ K then r₁ p else r₂ p) := by
  funext i
  unfold merge
  split
  · rename_i hi
    exact PairComplete.val_agree _ (by simp only [ite_eq_left hi])
  · rename_i hi
    exact PairComplete.val_agree _ (by simp only [ite_eq_right hi])

open Cleap.Std (val) in
/-- Where the two vocabularies meet: root assignments that agree on `K` (`PairComplete.AgreeOn`,
the vocabulary of `Cmp`, `CmpF` and step V8) give valuations that agree on `K`'s subtrees. -/
theorem agreeRoots_val {K : Roots} {r r' : List Nat → GTerm} (h : PairComplete.AgreeOn K r r') :
    AgreeRoots K (val r) (val r') :=
  fun i hi => PairComplete.val_agree i (h _ hi)

/-! ## J1: raising fuel at the original valuation -/

/-- **J1.** A successful value of `A` at fuel `n` under `σ` stays one at every larger fuel, under
the same `σ`. -/
def Mono {α β : Type} [Semantics α β] (S : TypingCtx) (A : Nat → α) : Prop :=
  ∀ n m σ (u : β), n ≤ m → OK S σ → Instance σ (A n) u → Instance σ (A m) u

/-- A field that does not depend on fuel is monotone. -/
theorem Mono.const {α β : Type} [Semantics α β] (S : TypingCtx) (a : α) :
    Mono (β := β) S (fun _ => a) :=
  fun _ _ _ _ _ _ h => h

/-! ## G3: merging two fields -/

section Merge

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]

/-- **`Glue` relative to a shared part `X`** (J4, J5): an answer of each field, under valuations
that agree on `X`, is an answer of both at one fuel under one valuation, which keeps the first
valuation's `X`. With `X = []` it is `Glue` (`MergeOn.glue`). -/
def MergeOn (S : TypingCtx) (X : Roots) (A : Nat → α₁) (B : Nat → α₂) : Prop :=
  ∀ n₁ σ₁ (u : β₁) n₂ σ₂ (v : β₂), OK S σ₁ → OK S σ₂ → AgreeRoots X σ₁ σ₂ →
    Instance σ₁ (A n₁) u → Instance σ₂ (B n₂) v →
    ∃ n σ, OK S σ ∧ AgreeRoots X σ σ₁ ∧ Instance σ (A n) u ∧ Instance σ (B n) v

theorem MergeOn.glue {S : TypingCtx} {A : Nat → α₁} {B : Nat → α₂}
    (h : MergeOn (β₁ := β₁) (β₂ := β₂) S [] A B) : Glue (β₁ := β₁) (β₂ := β₂) S A B := by
  intro n₁ σ₁ u n₂ σ₂ v c₁ w₁ i₁ c₂ w₂ i₂
  obtain ⟨n, σ, ⟨c, w⟩, -, ia, ib⟩ := h n₁ σ₁ u n₂ σ₂ v ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ (AgreeRoots.nil _ _) i₁ i₂
  exact ⟨n, σ, c, w, ia, ib⟩

/-- **G3 (J1, J3, J4).** Two monotone fields, each reading a finite set of roots at every fuel,
whose read sets overlap only inside `X`, merge relative to `X`: raise both witnesses to the larger
fuel under their own valuations (J1), then take the first's roots on `X` and its read set and the
second's elsewhere (J3). -/
theorem MergeOn.of_reads {S : TypingCtx} {X : Roots} {A : Nat → α₁} {B : Nat → α₂}
    (KA KB : Nat → Roots) (hA : ∀ n, Reads S (KA n) (A n)) (hB : ∀ n, Reads S (KB n) (B n))
    (hov : ∀ n p, p ∈ KA n → p ∈ KB n → p ∈ X)
    (mA : Mono (β := β₁) S A) (mB : Mono (β := β₂) S B) :
    MergeOn (β₁ := β₁) (β₂ := β₂) S X A B := by
  intro n₁ σ₁ u n₂ σ₂ v h₁ h₂ hx i₁ i₂
  -- J1: raise each witness at its own valuation.
  let n := max n₁ n₂
  have j₁ : Instance σ₁ (A n) u := mA n₁ n σ₁ u (Nat.le_max_left _ _) h₁ i₁
  have j₂ : Instance σ₂ (B n) v := mB n₂ n σ₂ v (Nat.le_max_right _ _) h₂ i₂
  -- J3: merge by roots.
  let σ := merge (X ++ KA n) σ₁ σ₂
  have hσ : OK S σ := merge_ok h₁ h₂
  have hl : AgreeRoots (X ++ KA n) σ σ₁ := merge_left _ _ _
  have hr : AgreeRoots (KB n) σ σ₂ := by
    intro i hi
    by_cases hk : rootOf i ∈ X ++ KA n
    · rw [hl i hk]
      rcases List.mem_append.mp hk with h | h
      · exact hx i h
      · exact hx i (hov n _ h hi)
    · exact ite_eq_right hk
  refine ⟨n, σ, hσ, hl.mono fun p hp => List.mem_append_left _ hp, ?_, ?_⟩
  · exact (hA n).instance h₁ hσ (hl.mono (fun p hp => List.mem_append_right _ hp)).symm j₁
  · exact (hB n).instance h₂ hσ hr.symm j₂

/-- **G3.** Two monotone fields with disjoint read sets at every fuel glue. -/
theorem glue_of_disjoint {S : TypingCtx} {A : Nat → α₁} {B : Nat → α₂}
    (KA KB : Nat → Roots) (hA : ∀ n, Reads S (KA n) (A n)) (hB : ∀ n, Reads S (KB n) (B n))
    (hd : ∀ n p, p ∈ KA n → p ∉ KB n)
    (mA : Mono (β := β₁) S A) (mB : Mono (β := β₂) S B) : Glue (β₁ := β₁) (β₂ := β₂) S A B :=
  MergeOn.glue (MergeOn.of_reads KA KB hA hB (fun n p ha hb => absurd hb (hd n p ha)) mA mB)

end Merge

/-! ## G1: `Glue` is a property of the answer relation -/

/-- **G1.** `Glue` holds between a field and itself whenever the field's value is determined,
whatever it reads. -/
theorem glue_const {α β : Type} [Semantics α β] (S : TypingCtx) (A : Nat → α) (c : β)
    (h : ∀ n σ u, Instance σ (A n) u → u = c) : Glue (β₁ := β) (β₂ := β) S A A := by
  intro n₁ σ₁ u n₂ σ₂ v c₁ w₁ i₁ _ _ i₂
  have hu := h n₁ σ₁ u i₁
  have hv := h n₂ σ₂ v i₂
  subst hu; subst hv
  exact ⟨n₁, σ₁, c₁, w₁, i₁, i₁⟩

end Cleap.Bridge.PairFrame

/-! ## Axioms (pinned; C6) -/

/-- info: 'Cleap.Bridge.PairFrame.glue_const' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.glue_const
/-- info: 'Cleap.Bridge.PairFrame.reads_N' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.reads_N
/-- info: 'Cleap.Bridge.PairFrame.reads_B' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.reads_B
/-- info: 'Cleap.Bridge.PairFrame.merge_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.merge_ok
/-- info: 'Cleap.Bridge.PairFrame.merge_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.merge_val
/-- info: 'Cleap.Bridge.PairFrame.MergeOn.of_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.MergeOn.of_reads
/-- info: 'Cleap.Bridge.PairFrame.glue_of_disjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrame.glue_of_disjoint
