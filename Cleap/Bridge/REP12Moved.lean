import Cleap.Bridge.REP2Alike
library_module bridge

/-!
# Cleap.Bridge.REP12Moved: the same search under other identities (step REP12)

doc/TASK-LEAN-PARALLEL-478.md, REP12; doc/DESIGN.md D24, D33, Q22. `Follows` (step REP1.2) compares identities
literally. Here a relation `ρ` between identities says which identity of a generated value corresponds to which
of the reference, and **the relation is a parameter**: it is given before a map, a level or an answer is.

* `OneToOne ρ`: no identity has two partners, on either side.
* `Maps ρ D D'`: the same decisions in the same order, at corresponding identities.
* `Moved ρ a t t'`: the same shape, with choices at corresponding identities. `Alike` (step REP2) is the case
  of equality.
* `FollowsBy ρ o t e n`: at every map that the search of `t` reaches, and every corresponding one, both ask
  for corresponding identities, or both end in the same way.

`followsBy_of_moved` is the one demanded step; there and only there `OneToOne` is needed. `FollowsBy.run` is the
whole run, for every list of alternatives: the same value, the same alternatives left, the same events, and
when the alternatives run out, the same place waited for. `movedReading` is the correspondence of answers.

An identity without a partner has no rule: nothing is claimed about a value that demands one.

`FollowsBy.sameRun` and `FollowsBy.waits` refute **every** relation at once, or every one-to-one relation.
-/

namespace Cleap.Trace

open KicsLean

/-! ## Relations between identities -/

/-- Which identities correspond, the generated one first. -/
abbrev Corr : Type := ID → ID → Prop

/-- **One to one**: no identity has two partners, read in either direction. -/
structure OneToOne (ρ : Corr) : Prop where
  right : ∀ {i j j'}, ρ i j → ρ i j' → j = j'
  left : ∀ {i i' j}, ρ i j → ρ i' j → i = i'

/-- Literal equality, the relation of `Follows`. -/
def Literal : Corr := fun i j => i = j

theorem Literal.oneToOne : OneToOne Literal := ⟨fun h h' => h.symm.trans h', fun h h' => h.trans h'.symm⟩

/-- **Corresponding maps**: the same alternatives in the same order, each at corresponding identities. A map
with a decision at an identity without a partner corresponds to none. -/
inductive Maps (ρ : Corr) : DecisionMap → DecisionMap → Prop
  | nil : Maps ρ [] []
  | cons {i j : ID} {D D' : DecisionMap} (h : ρ i j) (k : Bool) (t : Maps ρ D D') :
      Maps ρ ((i, dec k) :: D) ((j, dec k) :: D')

namespace Maps

variable {ρ : Corr} {D D' : DecisionMap}

theorem two (h : Maps ρ D D') : TwoMap D ∧ TwoMap D' := by
  induction h with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | cons _ k _ ih => exact ⟨ih.1.cons _ k, ih.2.cons _ k⟩

/-- Corresponding maps have used the same alternatives. -/
theorem altsOf (h : Maps ρ D D') : Trace.altsOf D = Trace.altsOf D' := by
  induction h with
  | nil => rfl
  | cons _ k _ ih =>
    unfold Trace.altsOf at ih ⊢
    rw [List.map_cons, List.map_cons, List.reverse_cons, List.reverse_cons, ih]

/-- **A lookup is kept**: decided on one side is decided on the other, in the same way. This is what a
relation that isn't one to one loses. -/
theorem lookup (hρ : OneToOne ρ) (h : Maps ρ D D') {i j : ID} (hij : ρ i j) : D.lookup i = D'.lookup j := by
  induction h with
  | nil => rfl
  | @cons i' j' D D' h' k _ ih =>
    by_cases he : i = i'
    · subst he
      cases hρ.right hij h'
      rw [Grows.lookup_cons_self, Grows.lookup_cons_self]
    · have hj : j ≠ j' := fun hj => he (hρ.left hij (hj ▸ h'))
      rw [Grows.lookup_cons_ne he, Grows.lookup_cons_ne hj, ih]

/-- **Translated maps are unique.** -/
theorem unique (hρ : OneToOne ρ) (h : Maps ρ D D') {E : DecisionMap} (h' : Maps ρ D E) : D' = E := by
  induction h generalizing E with
  | nil => cases h'; rfl
  | cons hij k _ ih =>
    generalize hd : dec k = d at h'
    cases h' with
    | cons hij' k' t' => rw [hρ.right hij hij', ih t']

theorem literal (h : TwoMap D) : Maps Literal D D := by
  induction D with
  | nil => exact .nil
  | cons e D ih =>
    obtain ⟨i, d⟩ := e
    obtain ⟨k, hk⟩ := h _ List.mem_cons_self
    cases (show d = dec k from hk)
    exact .cons rfl k (ih fun e he => h e (List.mem_cons_of_mem _ he))

theorem eq_of_literal (h : Maps Literal D D') : D = D' := by
  induction h with
  | nil => rfl
  | cons h k _ ih => cases h; rw [ih]

/-- The places of the decisions, when the relation keeps places. -/
theorem places {π π' : ID → Option Nat} (hπ : ∀ i j, ρ i j → π i = π' j) (h : Maps ρ D D') :
    D.map (decisionView π) = D'.map (decisionView π') := by
  induction h with
  | nil => rfl
  | cons hij k _ ih => rw [List.map_cons, List.map_cons, ih, decisionView, decisionView, hπ _ _ hij]

end Maps

/-! ## Values that differ in their identities only -/

/-- Two bits of the same shape. -/
inductive MovedBit (ρ : Corr) : _root_.Bool.L → KicsLean.Bool.L → Prop
  | false : MovedBit ρ .false .false
  | true : MovedBit ρ .true .true
  | fail : MovedBit ρ .fail .fail
  | cut : MovedBit ρ .cut .cut
  | choice {i j : ID} (hij : ρ i j) {f : Nat → _root_.Bool.L} {g : Nat → KicsLean.Bool.L}
      (h : ∀ k, MovedBit ρ (f k) (g k)) : MovedBit ρ (.choice i [0, 0] f) (.choice j [0, 0] g)

/-- Two pairs of the same shape. -/
inductive MovedPair (ρ : Corr) {α β α' β' : Type} (R : α → α' → Prop) (S : β → β' → Prop) :
    Prod.L α β → Pair.L α' β' → Prop
  | mk {x : α} {y : β} {x' : α'} {y' : β'} (hx : R x x') (hy : S y y') :
      MovedPair ρ R S (.mk x y) (.mk x' y')
  | fail : MovedPair ρ R S .fail .fail
  | cut : MovedPair ρ R S .cut .cut
  | choice {i j : ID} (hij : ρ i j) {f : Nat → Prod.L α β} {g : Nat → Pair.L α' β'}
      (h : ∀ k, MovedPair ρ R S (f k) (g k)) : MovedPair ρ R S (.choice i [0, 0] f) (.choice j [0, 0] g)

/-- **A generated value and a reference value that differ in their identities only**, along `ρ`. -/
def Moved (ρ : Corr) : (a : Ty) → Own.L a → L a → Prop
  | .bit => MovedBit ρ
  | .pair a b => MovedPair ρ (Moved ρ a) (Moved ρ b)

/-- The outcomes of two probes: corresponding demands, or the same end. -/
inductive InStepBy (ρ : Corr) {α β : Type} (R : α → β → Prop) : Probe α → Probe β → Prop
  | value {x : α} {y : β} (h : R x y) : InStepBy ρ R (.value x) (.value y)
  | fail : InStepBy ρ R .fail .fail
  | cut : InStepBy ρ R .cut .cut
  | need {i j : ID} (hij : ρ i j) : InStepBy ρ R (.need i [0, 0]) (.need j [0, 0])

namespace Moved

variable {ρ : Corr}

theorem fail : (a : Ty) → Moved ρ a NonDet.fail NonDet.fail
  | .bit => MovedBit.fail
  | .pair _ _ => MovedPair.fail

theorem cut : (a : Ty) → Moved ρ a NonDet.cut NonDet.cut
  | .bit => MovedBit.cut
  | .pair _ _ => MovedPair.cut

theorem choice : (a : Ty) → {i j : ID} → ρ i j → {f : Nat → Own.L a} → {g : Nat → L a} →
    (∀ k, Moved ρ a (f k) (g k)) → Moved ρ a (NonDet.choice i [0, 0] f) (NonDet.choice j [0, 0] g)
  | .bit, _, _, hij, _, _, h => MovedBit.choice hij h
  | .pair _ _, _, _, hij, _, _, h => MovedPair.choice hij h

theorem choice2 {a : Ty} {i j : ID} (hij : ρ i j) {x y : Unit → Own.L a} {x' y' : Unit → L a}
    (hx : Moved ρ a (x ()) (x' ())) (hy : Moved ρ a (y ()) (y' ())) :
    Moved ρ a (Cleap.choice2 i x y) (kics.choice2 j x' y') :=
  .choice a hij fun
    | 0 => hx
    | 1 => hy
    | _ + 2 => .fail a

theorem lit : (b : Bool) → Moved ρ .bit (owners.lit b) (kics.lit b)
  | false => .false
  | true => .true

theorem fstO {a b : Ty} (n : Nat) {p : Own.L (.pair a b)} {p' : L (.pair a b)}
    (h : Moved ρ (.pair a b) p p') : Moved ρ a (Prod.L.fstO (β := Own.L b) p) (kics.fst n p') := by
  have key : ∀ k : Pair.L (L a) (L b) → L a,
      Moved ρ a (Prod.L.fstO (β := Own.L b) p) (KicsLean.fst.G k p') := fun k => by
    induction h with
    | mk hx _ => exact hx
    | fail => exact .fail a
    | cut => exact .cut a
    | choice hij _ ih => exact .choice a hij ih
  cases n <;> exact key _

theorem sndO {a b : Ty} (n : Nat) {p : Own.L (.pair a b)} {p' : L (.pair a b)}
    (h : Moved ρ (.pair a b) p p') : Moved ρ b (Prod.L.sndO (α := Own.L a) p) (kics.snd n p') := by
  have key : ∀ k : Pair.L (L a) (L b) → L b,
      Moved ρ b (Prod.L.sndO (α := Own.L a) p) (sndG k p') := fun k => by
    induction h with
    | mk _ hy => exact hy
    | fail => exact .fail b
    | cut => exact .cut b
    | choice hij _ ih => exact .choice b hij ih
  cases n <;> exact key _

theorem ite {a : Ty} (n : Nat) {x y : Unit → Own.L a} {x' y' : Unit → L a} {c : _root_.Bool.L}
    {c' : KicsLean.Bool.L} (hx : Moved ρ a (x ()) (x' ())) (hy : Moved ρ a (y ()) (y' ()))
    (h : MovedBit ρ c c') : Moved ρ a (Own.ite x y c) (kics.ite n x' y' c') := by
  have key : ∀ k : KicsLean.Bool.L → L a, Moved ρ a (Own.ite x y c) (iteG k x' y' c') := fun k => by
    induction h with
    | false => exact hx
    | true => exact hy
    | fail => exact .fail a
    | cut => exact .cut a
    | choice hij _ ih => exact .choice a hij ih
  cases n <;> exact key _

/-! ### One demanded step -/

variable {D D' : DecisionMap}

theorem probe_bit (hρ : OneToOne ρ) (hD : Maps ρ D D') {t : _root_.Bool.L} {t' : KicsLean.Bool.L}
    (h : MovedBit ρ t t') : InStepBy ρ (SameValue .bit) (Normalize.probe D t) (KicsLean.Bool.L.probe D' t') := by
  induction h with
  | false => exact .value ⟨false, rfl, rfl⟩
  | true => exact .value ⟨true, rfl, rfl⟩
  | fail => exact .fail
  | cut => exact .cut
  | @choice i j hij f g _ ih =>
    show InStepBy ρ _ ((KicsLean.Bool.L.probe D (.choice i [0, 0] _)).map _) _
    rw [InStep.probe_choice, InStep.probe_choice, canon_of_noAlias hD.two.1.noAlias,
      canon_of_noAlias hD.two.2.noAlias, hD.lookup hρ hij]
    cases D'.lookup j with
    | none => exact .need hij
    | some d =>
      dsimp only
      cases d.pick [0, 0] with
      | none => exact .fail
      | some k => exact ih k

/-- The first component is asked first, and the second only when the first is finished. -/
theorem pair_step {α β : Type} [NonDet α] [Normalize α] [NonDet β] [Normalize β] {a b : Ty}
    {o : Outputs α a} {o' : Outputs β b} {x : α} {y : β} {x' : L a} {y' : L b}
    (hx : InStepBy ρ (SameValue o) (Normalize.probe D x) (Normalize.probe D' x'))
    (hy : InStepBy ρ (SameValue o') (Normalize.probe D y) (Normalize.probe D' y')) :
    InStepBy ρ (SameValue (o.pair o')) (Prod.L.probe D (.mk x y)) (Pair.L.probe D' (.mk x' y')) := by
  show InStepBy ρ _ _ (Probe.seq2 Pair.L.mk (Normalize.probe D' x') (Normalize.probe D' y'))
  rw [Cleap.Std.ProdStep.probe_mk]
  generalize Normalize.probe D x = p at hx
  generalize Normalize.probe D y = q at hy
  generalize Normalize.probe D' x' = p' at hx
  generalize Normalize.probe D' y' = q' at hy
  cases hx with
  | value h =>
    obtain ⟨v, rfl, rfl⟩ := h
    cases hy with
    | value h =>
      obtain ⟨w, rfl, rfl⟩ := h
      exact .value ⟨(v, w), rfl, rfl⟩
    | fail => exact .fail
    | cut => exact .cut
    | need h => exact .need h
  | fail => exact .fail
  | cut => exact .cut
  | need h => exact .need h

theorem probe_pair (hρ : OneToOne ρ) (hD : Maps ρ D D') {α β : Type} [NonDet α] [Normalize α] [NonDet β]
    [Normalize β] {a b : Ty} {o : Outputs α a} {o' : Outputs β b} {R : α → L a → Prop} {S : β → L b → Prop}
    (hR : ∀ {x x'}, R x x' → InStepBy ρ (SameValue o) (Normalize.probe D x) (Normalize.probe D' x'))
    (hS : ∀ {y y'}, S y y' → InStepBy ρ (SameValue o') (Normalize.probe D y) (Normalize.probe D' y'))
    {t : Prod.L α β} {t' : Pair.L (L a) (L b)} (h : MovedPair ρ R S t t') :
    InStepBy ρ (SameValue (o.pair o')) (Prod.L.probe D t) (Pair.L.probe D' t') := by
  induction h with
  | mk hx hy => exact pair_step (hR hx) (hS hy)
  | fail => exact .fail
  | cut => exact .cut
  | @choice i j hij f g _ ih =>
    rw [Prod.L.probe, Pair.L.probe, canon_of_noAlias hD.two.1.noAlias,
      canon_of_noAlias hD.two.2.noAlias, hD.lookup hρ hij]
    cases D'.lookup j with
    | none => exact .need hij
    | some d =>
      dsimp only
      cases d.pick [0, 0] with
      | none => exact .fail
      | some k => exact ih k

/-- **One demanded step**: values that differ in their identities along a one-to-one relation ask for
corresponding identities at corresponding maps, or end in the same way. -/
theorem step (hρ : OneToOne ρ) (hD : Maps ρ D D') : (a : Ty) → {t : Own.L a} → {t' : L a} → Moved ρ a t t' →
    InStepBy ρ (SameValue (Own.outputs a)) (Normalize.probe D t) (Normalize.probe D' t')
  | .bit, _, _, h => probe_bit hρ hD h
  | .pair a b, _, _, h => probe_pair hρ hD (step hρ hD a) (step hρ hD b) h

end Moved

/-! ## Two searches in step -/

/-- **The generated value `t` follows the term `e` up to `ρ`.** The relation is fixed first: it depends neither on
the map nor on the answer. -/
def FollowsBy (ρ : Corr) {α : Type} [Normalize α] {a : Ty} (o : Outputs α a) (t : α) (e : Tm [] a)
    (n : Nat) : Prop :=
  ∀ d, ∀ D ∈ levels t d, ∀ D', Maps ρ D D' →
    InStepBy ρ (SameValue o) (Normalize.probe D t) (Normalize.probe D' (target e n))

theorem followsBy_of_moved {ρ : Corr} (hρ : OneToOne ρ) {a : Ty} {e : Tm [] a} {n : Nat} {t : Own.L a}
    (h : Moved ρ a t (target e n)) : FollowsBy ρ (Own.outputs a) t e n := fun _ _ _ _ hD => h.step hρ hD a

/-- **Reading a search with a list of alternatives**: probe, and at each open choice between two take the next
alternative. It uses the search's own probe, for any lifted type. -/
def drive {α : Type} [Normalize α] (t : α) : DecisionMap → List Bool → Walk α
  | D, [] => match Normalize.probe D t with
    | .value x => .ok x D []
    | .need i _ => .need i
    | .fail => .bad
    | .cut => .bad
    | .assume _ _ => .bad
  | D, k :: ks => match Normalize.probe D t with
    | .value x => .ok x D (k :: ks)
    | .need i ars => match isTwo ars with
      | true => drive t ((i, dec k) :: D) ks
      | false => .bad
    | .fail => .bad
    | .cut => .bad
    | .assume _ _ => .bad

/-- For the reference's types this is the reading of step C6. -/
theorem drive_whole {a : Ty} (x : L a) : ∀ (ks : List Bool) {D : DecisionMap}, TwoMap D →
    whole a x D ks ≠ .bad → drive x D ks = (whole a x D ks).bind fun v D ks => .ok (emb a v) D ks
  | ks, D, hD, hb => by
    rcases whole_tells hD.noAlias x with h | ⟨v, h, h'⟩ | ⟨i, h, _, h₀, h₁⟩
    · exact (hb (h ks)).elim
    · rw [h' D (Ext.refl D) ks]
      cases ks <;> (simp only [drive, h]; rfl)
    · cases ks with
      | nil => rw [h₀]; simp only [drive, h]; rfl
      | cons k ks =>
        rw [h₁] at hb ⊢
        rw [← drive_whole x ks (hD.cons i k) hb]
        simp only [drive, h]
        rfl

/-- Where the reference waits, by the reading of step C6. That one computes with the level as a variable. -/
theorem target_waits {a : Ty} {e : Tm [] a} {n : Nat} {ks : List Bool} {j : ID}
    (h : whole a (target e n) [] ks = .need j) : drive (target e n) [] ks = .need j := by
  rw [drive_whole _ ks (fun _ h => (List.not_mem_nil h).elim) (target_not_bad e n ks), h]
  rfl

/-- The outcomes of two readings: the same value, corresponding maps and the same alternatives left; or
waiting at corresponding identities. -/
inductive DriveBy (ρ : Corr) {α β : Type} (R : α → β → Prop) : Walk α → Walk β → Prop
  | ok {x : α} {y : β} {D D' : DecisionMap} (h : R x y) (hD : Maps ρ D D') (ks : List Bool) :
      DriveBy ρ R (.ok x D ks) (.ok y D' ks)
  | need {i j : ID} (hij : ρ i j) : DriveBy ρ R (.need i) (.need j)
  | bad : DriveBy ρ R .bad .bad

section Search

variable {ρ : Corr} {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e : Tm [] a} {n : Nat}

theorem mem_kids {i : ID} {D : DecisionMap} (hp : Normalize.probe D t = .need i [0, 0]) (E : DecisionMap) :
    E ∈ kids t D ↔ ∃ k, E = (i, dec k) :: D := by
  unfold kids
  rw [hp]
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    · exact ⟨true, List.mem_singleton.mp h⟩
  · rintro ⟨k, rfl⟩
    cases k
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **Every node of the generated search has its counterpart**, after as many decisions. -/
theorem FollowsBy.node (h : FollowsBy ρ o t e n) : ∀ d {D : DecisionMap}, D ∈ levels t d →
    ∃ D' ∈ levels (target e n) d, Maps ρ D D'
  | 0, D, hD => by
    cases List.mem_singleton.mp hD
    exact ⟨[], List.mem_singleton.mpr rfl, .nil⟩
  | d + 1, E, hE => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨D', hD', hm⟩ := h.node d hD
    have hs := h d D hD D' hm
    generalize hp : Normalize.probe D t = p at hs
    generalize hq : Normalize.probe D' (target e n) = q at hs
    cases hs with
    | need hij =>
      obtain ⟨k, rfl⟩ := (mem_kids hp E).mp hE
      exact ⟨_, List.mem_flatMap.mpr ⟨D', hD', (mem_kids hq _).mpr ⟨k, rfl⟩⟩, .cons hij k hm⟩
    | value _ => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim
    | fail => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim
    | cut => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim

/-- **No node of the reference is lost.** -/
theorem FollowsBy.node_back (h : FollowsBy ρ o t e n) : ∀ d {D' : DecisionMap}, D' ∈ levels (target e n) d →
    ∃ D ∈ levels t d, Maps ρ D D'
  | 0, D', hD => by
    cases List.mem_singleton.mp hD
    exact ⟨[], List.mem_singleton.mpr rfl, .nil⟩
  | d + 1, E, hE => by
    obtain ⟨D', hD', hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨D, hD, hm⟩ := h.node_back d hD'
    have hs := h d D hD D' hm
    generalize hp : Normalize.probe D t = p at hs
    generalize hq : Normalize.probe D' (target e n) = q at hs
    cases hs with
    | need hij =>
      obtain ⟨k, rfl⟩ := (mem_kids hq E).mp hE
      exact ⟨_, List.mem_flatMap.mpr ⟨D, hD, (mem_kids hp _).mpr ⟨k, rfl⟩⟩, .cons hij k hm⟩
    | value _ => unfold kids at hE; rw [hq] at hE; exact (List.not_mem_nil hE).elim
    | fail => unfold kids at hE; rw [hq] at hE; exact (List.not_mem_nil hE).elim
    | cut => unfold kids at hE; rw [hq] at hE; exact (List.not_mem_nil hE).elim

theorem FollowsBy.drive_from (h : FollowsBy ρ o t e n) : ∀ (ks : List Bool) {d : Nat} {D D' : DecisionMap},
    D ∈ levels t d → Maps ρ D D' →
    DriveBy ρ (SameValue o) (drive t D ks) (drive (target e n) D' ks)
  | ks, d, D, D', hD, hm => by
    have hs := h d D hD D' hm
    generalize hp : Normalize.probe D t = p at hs
    generalize hq : Normalize.probe D' (target e n) = q at hs
    cases hs with
    | value hv => cases ks <;> (simp only [drive, hp, hq]; exact .ok hv hm _)
    | fail => cases ks <;> (simp only [drive, hp, hq]; exact .bad)
    | cut => cases ks <;> (simp only [drive, hp, hq]; exact .bad)
    | need hij => cases ks with
      | nil => simp only [drive, hp, hq]; exact .need hij
      | cons k ks =>
        simp only [drive, hp, hq, isTwo]
        exact h.drive_from ks (d := d + 1)
          (List.mem_flatMap.mpr ⟨D, hD, (mem_kids hp _).mpr ⟨k, rfl⟩⟩) (.cons hij k hm)

/-- **The two searches, read with the same alternatives.** -/
theorem FollowsBy.drive (h : FollowsBy ρ o t e n) (ks : List Bool) :
    DriveBy ρ (SameValue o) (Trace.drive t [] ks) (Trace.drive (target e n) [] ks) :=
  h.drive_from ks (d := 0) (List.mem_singleton.mpr rfl) .nil

/-! ## The whole run, against the source -/

/-- **What a reading of `t` says of the source's run**: the same value, the same alternatives left, and the
events are the decisions with their places; or both wait, at the same place. -/
def Tracks (ρ : Corr) (o : Outputs α a) (e : Tm [] a) : Walk α → Res (Val a) → Prop
  | .ok x D ks, .ok v s => x = o.lit v ∧ ks = s.input ∧
      ∃ D', Maps ρ D D' ∧ s.log.map eventView = D'.map (decisionView (placeOf e))
  | .need i, .need site => ∃ j, ρ i j ∧ placeOf e j = some site
  | _, _ => False

/-- **The whole run is kept**, for every list of alternatives. -/
theorem FollowsBy.run (h : FollowsBy ρ o t e n) (ks : List Bool) :
    Tracks ρ o e (Trace.drive t [] ks) (Trace.run e ks) := by
  have hd := h.drive ks
  have hs := run_sim e n ks
  rw [drive_whole _ ks (fun _ h => (List.not_mem_nil h).elim) (target_not_bad e n ks)] at hd
  generalize Trace.drive t [] ks = w at hd
  generalize whole a (target e n) [] ks = w' at hd hs
  generalize Trace.run e ks = r at hs
  cases w' with
  | ok v' D' ks' => cases r with
    | ok v s =>
      obtain ⟨rfl, W, hI⟩ := hs
      cases hd with
      | ok hv hm _ =>
        obtain ⟨u, rfl, hu⟩ := hv
        have : some v = some u := by rw [← read_emb a v, hu, read_emb]
        cases this
        exact ⟨rfl, hI.input.symm, D', hm, hI.log⟩
    | need => exact hs.elim
    | stuck => exact hs.elim
  | need j => cases r with
    | ok v s => exact hs.elim
    | need site =>
      cases hd with
      | need hij => exact ⟨j, hij, hs⟩
    | stuck => exact hs.elim
  | bad => cases r <;> exact hs.elim

/-- The same with places given to `t`'s own identities: the events are `t`'s decisions, and a run that has no
alternative left waits at the place of the identity that `t` waits for. -/
def TracksAt (π : ID → Option Nat) (o : Outputs α a) : Walk α → Res (Val a) → Prop
  | .ok x D ks, .ok v s => x = o.lit v ∧ ks = s.input ∧ s.log.map eventView = D.map (decisionView π)
  | .need i, .need site => π i = some site
  | _, _ => False

/-- **The whole run with places that are fixed before it.** -/
theorem FollowsBy.run_places (h : FollowsBy ρ o t e n) {π : ID → Option Nat}
    (hπ : ∀ i j, ρ i j → π i = placeOf e j) (ks : List Bool) :
    TracksAt π o (Trace.drive t [] ks) (Trace.run e ks) := by
  have hr := h.run ks
  generalize Trace.drive t [] ks = w at hr
  generalize Trace.run e ks = r at hr
  cases w <;> cases r <;> first | exact hr.elim | skip
  · obtain ⟨hv, hk, D', hm, hl⟩ := hr
    exact ⟨hv, hk, hl.trans (hm.places hπ).symm⟩
  · obtain ⟨j, hij, hj⟩ := hr
    exact (hπ _ _ hij).trans hj

/-! ## Answers -/

omit [Normalize α] in
theorem InStepBy.to_value {β : Type} {R : α → β → Prop} {p : Probe α} {q : Probe β} (h : InStepBy ρ R p q)
    {y : β} (hq : q = .value y) : ∃ x, p = .value x ∧ R x y := by
  cases h with
  | value h => cases hq; exact ⟨_, rfl, h⟩
  | fail => cases hq
  | cut => cases hq
  | need _ => cases hq

omit [Normalize α] in
theorem InStepBy.of_value {β : Type} {R : α → β → Prop} {p : Probe α} {q : Probe β} (h : InStepBy ρ R p q)
    {x : α} (hp : p = .value x) : ∃ y, q = .value y ∧ R x y := by
  cases h with
  | value h => cases hp; exact ⟨_, rfl, h⟩
  | fail => cases hp
  | cut => cases hp
  | need _ => cases hp

/-- An answer of `t` is one of the reference with the same value, at the corresponding map. -/
theorem FollowsBy.to_reference (h : FollowsBy ρ o t e n) {v : Val a} {x : Answer α} (hx : Derives o t v x) :
    x.value = o.lit v ∧ ∃ D', Maps ρ x.map D' ∧ DerivationOf (target e n) v ⟨emb a v, D'⟩ := by
  obtain ⟨⟨d, hD, hp⟩, hr⟩ := hx
  obtain ⟨D', hD', hm⟩ := h.node d hD
  obtain ⟨y, hq, u, hu, rfl⟩ := (h d _ hD D' hm).of_value hp
  rw [hu, o.read_lit] at hr
  cases hr
  exact ⟨hu, D', hm, ⟨d, hD', hq⟩, read_emb a v⟩

theorem FollowsBy.of_reference (h : FollowsBy ρ o t e n) {v : Val a} {y : Answer (L a)}
    (hy : DerivationOf (target e n) v y) : ∃ D, Maps ρ D y.map ∧ Derives o t v ⟨o.lit v, D⟩ := by
  obtain ⟨⟨d, hD', hq⟩, hr⟩ := hy
  obtain ⟨D, hD, hm⟩ := h.node_back d hD'
  obtain ⟨x, hp, u, rfl, hu⟩ := (h d D hD _ hm).to_value hq
  rw [hu, read_emb] at hr
  cases hr
  exact ⟨D, hm, ⟨d, hD, hp⟩, o.read_lit _⟩

/-- A node of the generated search is where the reading is after the node's own alternatives. -/
theorem FollowsBy.drive_node (h : FollowsBy ρ o t e n) : ∀ d {D : DecisionMap}, D ∈ levels t d →
    ∀ ks, Trace.drive t [] (altsOf D ++ ks) = Trace.drive t D ks
  | 0, D, hD, ks => by cases List.mem_singleton.mp hD; rfl
  | d + 1, E, hE, ks => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨D', _, hm⟩ := h.node d hD
    have hs := h d D hD D' hm
    generalize hp : Normalize.probe D t = p at hs
    generalize Normalize.probe D' (target e n) = q at hs
    cases hs with
    | need hij =>
      obtain ⟨k, rfl⟩ := (mem_kids hp E).mp hE
      rw [altsOf, List.map_cons, List.reverse_cons, altOf_dec, List.append_assoc]
      refine (h.drive_node d hD (k :: ks)).trans ?_
      simp only [Trace.drive, hp, isTwo]
    | value _ => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim
    | fail => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim
    | cut => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim

/-- An answer is what the reading of its own alternatives returns. -/
theorem FollowsBy.drive_answer (h : FollowsBy ρ o t e n) {x : Answer α} (hx : HasDerivation t x) :
    Trace.drive t [] (altsOf x.map) = .ok x.value x.map [] := by
  obtain ⟨d, hD, hp⟩ := hx
  have := h.drive_node d hD []
  rw [List.append_nil] at this
  rw [this]
  simp only [Trace.drive, hp]

/-- **The answers of `v` are the traces of `v`**, one to one: an answer is read by its own decisions, oldest
first. The relation is used in the proof, and neither function mentions it. -/
def movedReading (h : FollowsBy ρ o t e n) (v : Val a) :
    Reading { x : Answer α // Derives o t v x } { ks // Valid e v ks } where
  read x := ⟨altsOf x.1.map, by
    obtain ⟨_, D', hm, hd⟩ := h.to_reference x.2
    exact hm.altsOf ▸ (altsOf_spec hd).1⟩
  build ks := ⟨⟨o.lit v, (Trace.drive t [] ks.1).map⟩, by
    obtain ⟨hd, ha⟩ := derivationAt_spec ks.2 n
    obtain ⟨D, hm, hD⟩ := h.of_reference hd
    have := h.drive_answer hD.1
    rw [hm.altsOf, ha] at this
    rw [this]
    exact hD⟩
  read_build ks := Subtype.ext <| by
    obtain ⟨hd, ha⟩ := derivationAt_spec ks.2 n
    obtain ⟨D, hm, hD⟩ := h.of_reference hd
    have := h.drive_answer hD.1
    rw [hm.altsOf, ha] at this
    show altsOf (Trace.drive t [] ks.1).map = ks.1
    rw [this]
    exact hm.altsOf.trans ha
  build_read x := Subtype.ext <| by
    show (⟨o.lit v, (Trace.drive t [] (altsOf x.1.map)).map⟩ : Answer α) = x.1
    rw [h.drive_answer x.2.1, ← (h.to_reference x.2).1]
    rfl

/-! ## Equality is a special case -/

/-- At a node of the reference: where its reading is, and what its probe says. -/
theorem target_node (e : Tm [] a) (n : Nat) {d : Nat} {D : DecisionMap} (hD : D ∈ levels (target e n) d) :
    (∀ ks, Trace.drive (target e n) [] (altsOf D ++ ks) = Trace.drive (target e n) D ks) ∧
      ((∃ v, Normalize.probe D (target e n) = .value (emb a v)) ∨
        ∃ j, Normalize.probe D (target e n) = .need j [0, 0]) := by
  obtain ⟨hT, hw⟩ := levels_whole (target_not_bad e n) d hD
  have hb : ∀ ks, whole a (target e n) D ks ≠ .bad := fun ks => hw ks ▸ target_not_bad e n _
  constructor
  · intro ks
    rw [drive_whole _ _ (fun _ h => (List.not_mem_nil h).elim) (target_not_bad e n _),
      drive_whole _ _ hT (hb ks), hw]
  · rcases whole_tells hT.noAlias (target e n) with h | ⟨v, h, _⟩ | ⟨j, h, _⟩
    · exact (hb [] (h [])).elim
    · exact .inl ⟨v, h⟩
    · exact .inr ⟨j, h⟩

/-- **What is proved up to equality holds literally**, so the theorems of step REP1 apply to it. -/
theorem FollowsBy.follows (h : FollowsBy Literal o t e n) : Follows o t e n := fun d D hD => by
  obtain ⟨D', _, hm⟩ := h.node d hD
  have hs := h d D hD D' hm
  cases hm.eq_of_literal
  generalize Normalize.probe D t = p at hs ⊢
  generalize Normalize.probe D (target e n) = q at hs ⊢
  cases hs with
  | value h => exact .value h
  | fail => exact .fail
  | cut => exact .cut
  | need h => cases h; exact .need _ _

/-- **`Follows` is the case of equality**: nothing is lost and nothing gained. -/
theorem follows_iff : Follows o t e n ↔ FollowsBy Literal o t e n := by
  refine ⟨fun h d D hD D' hm => ?_, FollowsBy.follows⟩
  cases hm.eq_of_literal
  have hD' : D ∈ levels (target e n) d := StepsWith.levels h d ▸ hD
  have hs := h d D hD
  generalize Normalize.probe D t = p at hs ⊢
  rcases (target_node e n hD').2 with ⟨v, hq⟩ | ⟨j, hq⟩ <;> rw [hq] at hs ⊢ <;> cases hs
  · exact .value ‹_›
  · exact .need rfl

/-- **Two different identities waited for refute equality.** -/
theorem not_literal (ks : List Bool) {i j : ID} (hne : i ≠ j) (hi : Trace.drive t [] ks = .need i)
    (hj : Trace.drive (target e n) [] ks = .need j) : ¬ Follows o t e n := fun h => by
  have := (follows_iff.mp h).drive ks
  rw [hi, hj] at this
  cases this with
  | need h => exact hne h

/-- A smaller relation proves less: what holds up to `ρ` holds up to a larger one-to-one relation. -/
theorem FollowsBy.mono {ρ' : Corr} (hρ : OneToOne ρ') (hs : ∀ i j, ρ i j → ρ' i j) (h : FollowsBy ρ o t e n) :
    FollowsBy ρ' o t e n := fun d D hD D' hm => by
  obtain ⟨E, _, hE⟩ := h.node d hD
  have : ∀ {D E : DecisionMap}, Maps ρ D E → Maps ρ' D E := fun h => by
    induction h with
    | nil => exact .nil
    | cons h k _ ih => exact .cons (hs _ _ h) k ih
  cases (this hE).unique hρ hm
  have hs' := h d D hD _ hE
  generalize Normalize.probe D t = p at hs' ⊢
  generalize Normalize.probe D' (target e n) = q at hs' ⊢
  cases hs' with
  | value h => exact .value h
  | fail => exact .fail
  | cut => exact .cut
  | need h => exact .need (hs _ _ h)

/-! ## Refutations, for every relation at once -/

/-- Whether a reading and a run end alike: the same value and the same alternatives left, or both waiting.
It looks at no identity and at no place. -/
def sameRun (o : Outputs α a) : Walk α → Res (Val a) → Bool
  | .ok x _ ks, .ok v s => match o.read x with
    | some w => decide (w = v) && decide (ks = s.input)
    | none => false
  | .need _, .need _ => true
  | _, _ => false

theorem FollowsBy.sameRun (h : FollowsBy ρ o t e n) (ks : List Bool) :
    Trace.sameRun o (Trace.drive t [] ks) (Trace.run e ks) = true := by
  have hr := h.run ks
  generalize Trace.drive t [] ks = w at hr
  generalize Trace.run e ks = r at hr
  cases w <;> cases r <;> first | exact hr.elim | skip
  · obtain ⟨rfl, rfl, _⟩ := hr
    simp only [Trace.sameRun, o.read_lit, decide_true, Bool.and_self]
  · rfl

/-- A finished reading leaves what follows. -/
theorem drive_app : ∀ (ks : List Bool) {D E : DecisionMap} {x : α} {rest : List Bool} (more : List Bool),
    Trace.drive t D ks = .ok x E rest → Trace.drive t D (ks ++ more) = .ok x E (rest ++ more)
  | [], D, E, x, rest, more, h => by
    simp only [Trace.drive] at h
    generalize hp : Normalize.probe D t = p at h
    cases p <;> cases h
    cases more <;> simp only [List.nil_append, Trace.drive, hp]
  | k :: ks, D, E, x, rest, more, h => by
    simp only [Trace.drive] at h
    generalize hp : Normalize.probe D t = p at h
    cases p with
    | value y => cases h; simp only [List.cons_append, Trace.drive, hp]
    | need i ars =>
      dsimp only at h
      simp only [List.cons_append, Trace.drive, hp]
      cases ht : isTwo ars with
      | true => rw [ht] at h; exact drive_app ks more h
      | false => rw [ht] at h; cases h
    | fail => cases h
    | cut => cases h
    | assume _ _ => cases h

/-- Whether a reading is finished. -/
def finished {β : Type} : Walk β → Bool
  | .ok _ _ _ => true
  | .need _ => false
  | .bad => false

/-- **Finitely many lists are enough**: when both are finished and agree, they agree on every longer list. -/
theorem sameRun_app {ks : List Bool} (more : List Bool) (hf : finished (Trace.drive t [] ks) = true)
    (h : Trace.sameRun o (Trace.drive t [] ks) (Trace.run e ks) = true) :
    Trace.sameRun o (Trace.drive t [] (ks ++ more)) (Trace.run e (ks ++ more)) = true := by
  generalize hw : Trace.drive t [] ks = w at h hf
  generalize hr : Trace.run e ks = r at h
  cases w with
  | need _ => cases hf
  | bad => cases hf
  | ok x E rest => cases r with
    | need _ => cases h
    | stuck => cases h
    | ok v s =>
      rw [drive_app ks more hw, run_local e ks more hr]
      simp only [Trace.sameRun] at h ⊢
      generalize o.read x = y at h ⊢
      cases y with
      | none => cases h
      | some w =>
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨h₁, decide_eq_true (congrArg (· ++ more) (of_decide_eq_true h₂))⟩

/-- **No renaming helps**: when one list of alternatives ends otherwise, no relation whatever relates the two. -/
theorem no_relation (ks : List Bool)
    (h : Trace.sameRun o (Trace.drive t [] ks) (Trace.run e ks) = false) (ρ : Corr) : ¬ FollowsBy ρ o t e n :=
  fun hf => Bool.false_ne_true (h.symm.trans (hf.sameRun ks))

/-- The relation has to pair the identities that the two wait for. -/
theorem FollowsBy.waits (h : FollowsBy ρ o t e n) (ks : List Bool) {i j : ID}
    (hi : Trace.drive t [] ks = .need i) (hj : Trace.drive (target e n) [] ks = .need j) : ρ i j := by
  have := h.drive ks
  rw [hi, hj] at this
  cases this
  assumption

/-- **One identity at two places**: no one-to-one relation serves both runs, though each run alone may have one. -/
theorem no_oneToOne (ks ks' : List Bool) {i j j' : ID} (hne : j ≠ j')
    (hi : Trace.drive t [] ks = .need i) (hj : Trace.drive (target e n) [] ks = .need j)
    (hi' : Trace.drive t [] ks' = .need i) (hj' : Trace.drive (target e n) [] ks' = .need j') (ρ : Corr)
    (hρ : OneToOne ρ) : ¬ FollowsBy ρ o t e n :=
  fun h => hne (hρ.right (h.waits ks hi hj) (h.waits ks' hi' hj'))

/-! ## What the relation leaves out, exactly -/

/-- The identities at which the two wait, for the same alternatives. -/
def Waits (t : α) (e : Tm [] a) (n : Nat) : Corr := fun i j =>
  ∃ ks, Trace.drive t [] ks = .need i ∧ Trace.drive (target e n) [] ks = .need j

/-- Any two identities. -/
def Any : Corr := fun _ _ => True

omit [Normalize α] in
theorem DriveBy.any {β : Type} {R : α → β → Prop} {w : Walk α} {w' : Walk β} (h : DriveBy ρ R w w') :
    DriveBy Any R w w' := by
  cases h with
  | ok h hD ks =>
    refine .ok h ?_ ks
    induction hD with
    | nil => exact .nil
    | cons _ k _ ih => exact .cons trivial k ih
  | need _ => exact .need trivial
  | bad => exact .bad

/-- Readings that end alike take the same step at corresponding nodes. -/
theorem same_step (h : ∀ ks, DriveBy Any (SameValue o) (Trace.drive t [] ks) (Trace.drive (target e n) [] ks))
    {d : Nat} {D D' : DecisionMap} (hm : Maps (Waits t e n) D D') (hD' : D' ∈ levels (target e n) d)
    (hD : ∀ ks, Trace.drive t [] (altsOf D ++ ks) = Trace.drive t D ks) :
    InStepBy (Waits t e n) (SameValue o) (Normalize.probe D t) (Normalize.probe D' (target e n)) := by
  obtain ⟨hw, hq⟩ := target_node e n hD'
  rw [← hm.altsOf] at hw
  have h₀ : ∀ ks, DriveBy Any (SameValue o) (Trace.drive t D ks) (Trace.drive (target e n) D' ks) :=
    fun ks => hD ks ▸ hw ks ▸ h (altsOf D ++ ks)
  have hn := h₀ []
  have hf := h₀ [false]
  have hW : ∀ i j, Trace.drive t D [] = .need i → Trace.drive (target e n) D' [] = .need j →
      Waits t e n i j := fun i j hi hj => ⟨altsOf D ++ [], (hD []).trans hi, (hw []).trans hj⟩
  generalize hp : Normalize.probe D t = p
  rcases hq with ⟨v, hq⟩ | ⟨j, hq⟩ <;> rw [hq]
  · cases p <;> simp only [Trace.drive, hp, hq] at hn <;> cases hn
    exact .value ‹_›
  · cases p with
    | need i ars =>
      cases ht : isTwo ars with
      | true =>
        cases isTwo_eq ht
        exact .need (hW i j (by simp only [Trace.drive, hp]) (by simp only [Trace.drive, hq]))
      | false =>
        simp only [Trace.drive, hp, hq, ht, show isTwo [0, 0] = true from rfl] at hf
        generalize hr : (Normalize.probe ((j, dec false) :: D') (target e n)) = r at hf
        obtain ⟨_, hq'⟩ := target_node e n (d := d + 1)
          (List.mem_flatMap.mpr ⟨D', hD', (mem_kids hq _).mpr ⟨false, rfl⟩⟩)
        rcases hq' with ⟨v, hq'⟩ | ⟨j', hq'⟩ <;> rw [hr] at hq' <;> subst hq' <;> cases hf
    | value _ => simp only [Trace.drive, hp, hq] at hn; cases hn
    | fail => simp only [Trace.drive, hp, hq] at hn; cases hn
    | cut => simp only [Trace.drive, hp, hq] at hn; cases hn
    | assume _ _ => simp only [Trace.drive, hp, hq] at hn; cases hn

theorem same_node (h : ∀ ks, DriveBy Any (SameValue o) (Trace.drive t [] ks) (Trace.drive (target e n) [] ks)) :
    ∀ d {D : DecisionMap}, D ∈ levels t d →
      (∃ D' ∈ levels (target e n) d, Maps (Waits t e n) D D') ∧
        ∀ ks, Trace.drive t [] (altsOf D ++ ks) = Trace.drive t D ks
  | 0, D, hD => by
    cases List.mem_singleton.mp hD
    exact ⟨⟨[], List.mem_singleton.mpr rfl, .nil⟩, fun _ => rfl⟩
  | d + 1, E, hE => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨⟨D', hD', hm⟩, hw⟩ := same_node h d hD
    have hs := same_step h hm hD' hw
    generalize hp : Normalize.probe D t = p at hs
    generalize hq : Normalize.probe D' (target e n) = q at hs
    cases hs with
    | need hij =>
      obtain ⟨k, rfl⟩ := (mem_kids hp E).mp hE
      refine ⟨⟨_, List.mem_flatMap.mpr ⟨D', hD', (mem_kids hq _).mpr ⟨k, rfl⟩⟩, .cons hij k hm⟩, fun ks => ?_⟩
      rw [altsOf, List.map_cons, List.reverse_cons, altOf_dec, List.append_assoc]
      refine (hw (k :: ks)).trans ?_
      simp only [Trace.drive, hp, isTwo]
    | value _ => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim
    | fail => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim
    | cut => unfold kids at hE; rw [hp] at hE; exact (List.not_mem_nil hE).elim

/-- **What a one-to-one relation leaves out, exactly.** There is one that relates the two, if and only if every
list of alternatives gives the same value and the same rest or makes both wait, and the identities waited for
pair up one to one **over all lists together**. The second condition is the one that a renaming for each run
doesn't have. This says when a relation exists; it is no way to find one, since `Waits` is read off the runs. -/
theorem exists_relation : (∃ ρ, OneToOne ρ ∧ FollowsBy ρ o t e n) ↔
    (∀ ks, DriveBy Any (SameValue o) (Trace.drive t [] ks) (Trace.drive (target e n) [] ks)) ∧
      OneToOne (Waits t e n) := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    have hW : ∀ {i j}, Waits t e n i j → ρ i j := fun ⟨ks, hi, hj⟩ => h.waits ks hi hj
    exact ⟨fun ks => (h.drive ks).any, fun a b => hρ.right (hW a) (hW b), fun a b => hρ.left (hW a) (hW b)⟩
  · rintro ⟨h, hW⟩
    refine ⟨_, hW, fun d D hD D' hm => ?_⟩
    obtain ⟨⟨E, hE, hm'⟩, hw⟩ := same_node h d hD
    cases hm'.unique hW hm
    exact same_step h hm hE hw

end Search

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Moved.step' depends on axioms: [propext] -/
#guard_msgs in #print axioms Moved.step
/-- info: 'Cleap.Trace.FollowsBy.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FollowsBy.run
/-- info: 'Cleap.Trace.FollowsBy.run_places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FollowsBy.run_places
/-- info: 'Cleap.Trace.movedReading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms movedReading
/-- info: 'Cleap.Trace.no_relation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_relation
/-- info: 'Cleap.Trace.exists_relation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_relation
/-- info: 'Cleap.Trace.drive' does not depend on any axioms -/
#guard_msgs in #print axioms drive

end Cleap.Trace
