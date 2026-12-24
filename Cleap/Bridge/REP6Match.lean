import Cleap.Bridge.REP2Alike
import Cleap.Bridge.REP3Demand
library_module bridge

/-!
# Cleap.Bridge.REP6Match: a generated `match` on a known pair (step REP6)

doc/TASK-LEAN-AFTER-451.md, REP6; doc/DESIGN.md D24, D33, Q22. It joins two developments. `Alike` (step REP2) relates
a lifted value to its reference by shape; `Exposes` (step REP3) is what a consumer of a pair needs at one map.

* **From shape to exposure.** `AlikePair R S` gives that both pairs are known (`AlikePair.known`, `knownRef`) and that
  their constructors are exposed in step at every map, with `R` and `S` on the fields (`AlikePair.exposes`). None of
  the three needs a normalizer. `Alike.exposes_fields` weakens the relations to what probes of the fields ask; that
  one takes the owners' normalizers (`Alike.inStep`).
* **Two consumers of alike pairs give alike results** (`AlikePair.consumer`), if what they go on with is alike. Unlike
  REP3's rule it speaks of values and not of one map, so it holds inside a larger term too. It needs more: the shapes of
  all alternatives, also of those that no map selects.
* **The translation with a generated `match` in it.** `matched M` is the runtime `owners` with the functions `M` for the
  projections of a pair of bits. If they satisfy `Reads`, the translation of *every* term is alike to the reference
  (`matched_alike`). So a query follows its term if it is that translation by computation (`follows_of_match`). The
  function that the generator wrote isn't compared with the owner's projection: they differ on an unknown pair.
* **Rounds**: `Follows.sameRun`.
-/

namespace Cleap.Trace

open KicsLean
open Cleap.Trace.Demand

/-! ## From shape to exposure -/

namespace AlikePair

variable {α β α' β' : Type} {R : α → α' → Prop} {S : β → β' → Prop}

/-- No unknown stands where the constructor is asked for. -/
theorem known {p : Prod.L α β} {p' : Pair.L α' β'} (h : AlikePair R S p p') : Known p := by
  induction h with
  | mk => trivial
  | fail => trivial
  | cut => trivial
  | choice _ _ _ ih => exact ih

theorem knownRef {p : Prod.L α β} {p' : Pair.L α' β'} (h : AlikePair R S p p') : KnownRef p' := by
  induction h with
  | mk => trivial
  | fail => trivial
  | cut => trivial
  | choice _ _ _ ih => exact ih

/-- **Alike pairs expose their constructors in step at every map, with the original relations on the fields.** The
converse would need the alternatives that the map doesn't pick. -/
theorem exposes [NonDet α] [NonDet β] [NonDet α'] [NonDet β'] (D : DecisionMap) {p : Prod.L α β} {p' : Pair.L α' β'}
    (h : AlikePair R S p p') : Exposes D (fun x x' => R x.1 x'.1 ∧ S x.2 x'.2) p p' := by
  induction h with
  | mk hx hy => exact .mk ⟨hx, hy⟩
  | fail => exact .fail
  | cut => exact .cut
  | choice i ars _ ih => exact .choice i ars fun _ k _ _ => ih k

/-- **Two consumers of alike pairs**, one for each side: their results are alike if what they go on with is. -/
theorem consumer [NonDet α] [NonDet β] [NonDet α'] [NonDet β'] {c : Ty} {k : α → β → Own.L c}
    {k' : α' → β' → L c} {m : Prod.L α β → Own.L c} {m' : Pair.L α' β' → L c} (hm : Reads k m) (hm' : ReadsRef k' m')
    (hk : ∀ {x y x' y'}, R x x' → S y y' → Alike c (k x y) (k' x' y')) {p : Prod.L α β} {p' : Pair.L α' β'}
    (h : AlikePair R S p p') : Alike c (m p) (m' p') := by
  induction h with
  | mk hx hy => rw [hm.pair, hm'.pair]; exact hk hx hy
  | fail => rw [hm.fail, hm'.fail]; exact .fail c
  | cut => rw [hm.cut, hm'.cut]; exact .cut c
  | choice i ars _ ih => rw [hm.choice, hm'.choice]; exact .choice c i ars ih

end AlikePair

/-- **Exposure with both fields in step as probes**, the premise of REP3's rules, from the shape. -/
theorem Alike.exposes_fields {a b : Ty} (D : DecisionMap) {p : Own.L (.pair a b)} {p' : L (.pair a b)}
    (h : Alike (.pair a b) p p') :
    Exposes D (Fields D (SameValue (Own.outputs a)) (SameValue (Own.outputs b))) p p' :=
  (AlikePair.exposes D h).imp fun _ _ hx => ⟨hx.1.inStep D a, hx.2.inStep D b⟩

/-- **REP3's rule for the first field of alike pairs of bits**, for any consumer that reads it, at any map and any
level of the reference. The second field is in no premise. -/
theorem AlikePair.first_step {p : Prod.L _root_.Bool.L _root_.Bool.L} {p' : Pair.L KicsLean.Bool.L KicsLean.Bool.L}
    (h : AlikePair AlikeBit AlikeBit p p') {m : Prod.L _root_.Bool.L _root_.Bool.L → _root_.Bool.L}
    (hm : Reads (fun x _ => x) m) (n : Nat) (D : DecisionMap) :
    InStep (SameValue .bit) (Normalize.probe D (m p)) (KicsLean.Bool.L.probe D (KicsLean.fst.L n p')) :=
  Exposes.consumer hm (reads_fst n) follow_bit follow_refBit (.inl h.known) h.knownRef
    ((h.exposes D).imp fun _ _ hx => Alike.probe_bit hx.1)

/-- **And for the second.** -/
theorem AlikePair.second_step {p : Prod.L _root_.Bool.L _root_.Bool.L} {p' : Pair.L KicsLean.Bool.L KicsLean.Bool.L}
    (h : AlikePair AlikeBit AlikeBit p p') {m : Prod.L _root_.Bool.L _root_.Bool.L → _root_.Bool.L}
    (hm : Reads (fun _ y => y) m) (n : Nat) (D : DecisionMap) :
    InStep (SameValue .bit) (Normalize.probe D (m p)) (KicsLean.Bool.L.probe D (sndL n p')) :=
  Exposes.consumer hm (reads_snd n) follow_bit follow_refBit (.inl h.known) h.knownRef
    ((h.exposes D).imp fun _ _ hx => Alike.probe_bit hx.2)

/-! ## The translation with a generated `match` -/

/-- The lifted pairs of bits. -/
abbrev BitPair : Type := Prod.L _root_.Bool.L _root_.Bool.L

/-- **The functions that stand for `.fst` and `.snd` of a pair of bits**, at each level, with the proof that they read
these fields. The proof is about known pairs only. -/
structure Matchers where
  fst : Nat → BitPair → _root_.Bool.L
  snd : Nat → BitPair → _root_.Bool.L
  reads_fst : ∀ n, Reads (fun x _ => x) (fst n)
  reads_snd : ∀ n, Reads (fun _ y => y) (snd n)

/-- The five equations at zero and at a successor: the generator writes a `match` by recursion on the level, so they
hold by computation only when the level is taken apart. -/
theorem reads_levels {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ] {k : α → β → γ} {m : Nat → Prod.L α β → γ}
    (h₀ : Reads k (m 0)) (h₁ : ∀ n, Reads k (m (n + 1))) : ∀ n, Reads k (m n)
  | 0 => h₀
  | n + 1 => h₁ n

/-- One generated `match` that returns the first field; `.snd` stays the owner's projection. -/
def Matchers.ofFst (m : Nat → BitPair → _root_.Bool.L) (h : ∀ n, Reads (fun x _ => x) (m n)) : Matchers :=
  ⟨m, fun _ => Prod.L.sndO, h, fun _ => reads_sndO⟩

/-- One that returns the second. -/
def Matchers.ofSnd (m : Nat → BitPair → _root_.Bool.L) (h : ∀ n, Reads (fun _ y => y) (m n)) : Matchers :=
  ⟨fun _ => Prod.L.fstO, m, fun _ => reads_fstO, h⟩

/-- The first projection at each type: the given function for a pair of bits, and the owner's elsewhere. -/
def Matchers.fstAt (M : Matchers) (n : Nat) : (a b : Ty) → Own.L (.pair a b) → Own.L a
  | .bit, .bit => M.fst n
  | .bit, .pair _ _ => Prod.L.fstO
  | .pair _ _, _ => Prod.L.fstO

def Matchers.sndAt (M : Matchers) (n : Nat) : (a b : Ty) → Own.L (.pair a b) → Own.L b
  | .bit, .bit => M.snd n
  | .bit, .pair _ _ => Prod.L.sndO
  | .pair _ _, _ => Prod.L.sndO

/-- **The owners' runtime with these functions for the projections.** -/
def matched (M : Matchers) : Runtime :=
  { owners with
    fst := fun {a b} n => M.fstAt n a b
    snd := fun {a b} n => M.sndAt n a b }

theorem Matchers.fstAt_alike (M : Matchers) (n : Nat) : {a b : Ty} → {p : Own.L (.pair a b)} → {p' : L (.pair a b)} →
    Alike (.pair a b) p p' → Alike a (M.fstAt n a b p) (kics.fst n p')
  | .bit, .bit, _, _, h => AlikePair.consumer (c := .bit) (M.reads_fst n) (Demand.reads_fst n) (fun hx _ => hx) h
  | .bit, .pair _ _, _, _, h => .fstO n h
  | .pair _ _, _, _, _, h => .fstO n h

theorem Matchers.sndAt_alike (M : Matchers) (n : Nat) : {a b : Ty} → {p : Own.L (.pair a b)} → {p' : L (.pair a b)} →
    Alike (.pair a b) p p' → Alike b (M.sndAt n a b p) (kics.snd n p')
  | .bit, .bit, _, _, h => AlikePair.consumer (c := .bit) (M.reads_snd n) (Demand.reads_snd n) (fun _ hy => hy) h
  | .bit, .pair _ _, _, _, h => .sndO n h
  | .pair _ _, _, _, _, h => .sndO n h

/-- **The translation with a generated `match` is alike to the reference**, for every term and in any environment. As
`tr_alike` of step REP2, with the two projections by `Matchers.fstAt_alike` and `sndAt_alike`. -/
theorem trMatched_alike (M : Matchers) (n : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) {τ : Row (matched M).Name Γ}
    {τ' : Row kics.Name Γ}, RowAlike τ τ' → ∀ (s : Supply) (i : Nat),
      Alike a (tr (matched M) n e τ s i) (tr kics n e τ' s i)
  | _, _, .lit b, _, _, _, _, _ => .lit b
  | _, a, .choice _ e₀ e₁, τ, τ', h, s, i =>
    Alike.choice2 (a := a) (.prog ((i + e₀.sites + e₁.sites) :: s)) (x := fun _ => tr (matched M) n e₀ τ s i)
      (y := fun _ => tr (matched M) n e₁ τ s (i + e₀.sites)) (x' := fun _ => tr kics n e₀ τ' s i)
      (y' := fun _ => tr kics n e₁ τ' s (i + e₀.sites)) (trMatched_alike M n e₀ h s _) (trMatched_alike M n e₁ h s _)
  | _, _, .ite c e₀ e₁, _, _, h, s, i =>
    .ite n (trMatched_alike M n e₀ h s _) (trMatched_alike M n e₁ h s _) (trMatched_alike M n c h s i)
  | _, _, .pair e₁ e₂, _, _, h, s, i => AlikePair.mk (trMatched_alike M n e₁ h s i) (trMatched_alike M n e₂ h s _)
  | _, _, .fst e, _, _, h, s, i => M.fstAt_alike n (trMatched_alike M n e h s i)
  | _, _, .snd e, _, _, h, s, i => M.sndAt_alike n (trMatched_alike M n e h s i)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, i => h.get_code x (i :: s)
  | _, _, .letS e e', _, _, h, s, i => trMatched_alike M n e' (.shared (trMatched_alike M n e h s i) h) s _
  | _, _, .letN e e', _, _, h, s, i => trMatched_alike M n e' (.code (fun s' => trMatched_alike M n e h s' 0) h) s i

theorem matched_alike (M : Matchers) {a : Ty} (e : Tm [] a) (n : Nat) (s : Supply) :
    Alike a (program (matched M) e n s) (program kics e n s) := trMatched_alike M n e .nil s 0

/-- **A program that is the translation of `e` with the generated `match` in it follows `e`.** The equation is one of
values at a level and at the root supply, and is meant to hold by computation; the `match` stands on both sides, so
none of its equations is used for it. -/
theorem follows_of_match (M : Matchers) {a : Ty} (e : Tm [] a) (n : Nat) {t : Own.L a}
    (h : t = program (matched M) e n Supply.root) : Follows (Own.outputs a) t e n :=
  follows_of_alike (h ▸ matched_alike M e n Supply.root)

/-! ## Rounds -/

/-- The reference translation of a term as a program, with the type at which its normalizer is found. -/
def reference {a : Ty} (e : Tm [] a) : Program (L a) := program kics e

/-- **A program that follows a term has the term's rounds**, at every node budget: answers that match in order with the
same decisions, the same flags, and the same number of nodes. From the steps at reached maps, and not from final
answers. -/
theorem Follows.sameRun {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {P : Program α} {e : Tm [] a} {n : Nat}
    (h : Follows o (P n Supply.root) e n) (budget : Nat) :
    SameRun (SameValue o) (searchAt P n budget) (searchAt (reference e) n budget) := search_sameRun h budget

/-- **The level of the reference's projection isn't seen** on the translation of a term, since that is a known pair.
Two consumers with one continuation ask the same of it. -/
theorem refReads_same {α β γ δ : Type} [NonDet α] [NonDet β] [NonDet γ] {obs : DecisionMap → γ → Probe δ}
    {k : α → β → γ} {m m' : Pair.L α β → γ} (h : ReadsRef k m) (h' : ReadsRef k m') (hf : Follow obs)
    (D : DecisionMap) {p : Pair.L α β} (hp : KnownRef p) : obs D (m p) = obs D (m' p) :=
  (h.obs_eq hf D p hp).trans (h'.obs_eq hf D p hp).symm

/-- What a round costs and how it ends: the number of answers, the flags, the number of nodes. -/
def roundOf {α : Type} (r : Result α) : Nat × Flags × Nat := (r.answers.length, r.flags, r.nodes)

theorem matched_length {α β : Type} {R : α → β → Prop} {xs : List (Answer α)} {ys : List (Answer β)}
    (h : Matched R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem Follows.roundOf_eq {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {P : Program α} {e : Tm [] a}
    {n : Nat} (h : Follows o (P n Supply.root) e n) (budget : Nat) :
    roundOf (searchAt P n budget) = roundOf (searchAt (reference e) n budget) := by
  have hr := h.sameRun budget
  unfold roundOf
  rw [matched_length hr.answers, hr.flags, hr.nodes]

/-! ## Which terms the command takes -/

/-- Whether a term has no `if`. -/
def Tm.noIte : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .lit _ => true
  | _, _, .choice _ e₀ e₁ => e₀.noIte && e₁.noIte
  | _, _, .ite _ _ _ => false
  | _, _, .pair e₁ e₂ => e₁.noIte && e₂.noIte
  | _, _, .fst e => e.noIte
  | _, _, .snd e => e.noIte
  | _, _, .var _ => true
  | _, _, .call _ => true
  | _, _, .letS e e' => e.noIte && e'.noIte
  | _, _, .letN e e' => e.noIte && e'.noIte

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.follows_of_match' does not depend on any axioms -/
#guard_msgs in #print axioms follows_of_match

end Cleap.Trace
