import Cleap.Std.ProdCore
library_module generator

/-!
# Cleap.Std.ProdProj: the projection of an unopened pair, as an operand (step P11.0)

doc/TASK-P11.md P11.0, M1; Fable's ruling 1 on P11. A query that constrains a free pair through its
own projection (`atom!(1 ≤ p.1) &> p`) needs the field of the pair **without opening the pair**: the
search opens it at the post (`preparePost`, step S9), and legality reads a projection as an atom
operand (`OpsLegal.proj`, step S10). The lift reads `p.1` and `p.2` in an `atom!` operand as the
owner's structural projections `Prod.L.fstP`, `Prod.L.sndP` (`Cleap.Meta.LiftOwner.projections`).

* A pair hole `i` projects to the hole at the field's ID `.arg k i`: the ID that narrowing and
  `preparePost` give the field. It is `narrow` without the choice at `i`, which, for a type with
  one constructor, carries no information.
* `mk x y` projects to its field; a choice and a guard above the pair are kept above the field.

The projection is an **operand only**: a field hole of an unopened pair is not in any scope, so
`GoodS Γ p → GoodS Γ (fstP p)` is false (Fable's ruling 1). An atom over it is still good, since
a guard's goodness doesn't read the atom's references (`KicsLean.OpsGoodS.hole`).
-/

namespace Prod.L

open KicsLean

variable {α β : Type} [NonDet α] [NonDet β]

/-- **The first projection** of a pair, structural, without opening a pair hole. -/
def fstP : Prod.L α β → α
  | .mk x _ => x
  | .choice i ars alts => NonDet.choice i ars fun k => fstP (alts k)
  | .guard g c x => NonDet.guard g c (fstP x)
  | .fail => NonDet.fail
  | .cut => NonDet.cut
  | .hole i => NonDet.hole (.arg 0 i)

/-- **The second projection** of a pair, structural, without opening a pair hole. -/
def sndP : Prod.L α β → β
  | .mk _ y => y
  | .choice i ars alts => NonDet.choice i ars fun k => sndP (alts k)
  | .guard g c x => NonDet.guard g c (sndP x)
  | .fail => NonDet.fail
  | .cut => NonDet.cut
  | .hole i => NonDet.hole (.arg 1 i)

omit [NonDet β] in
/-- The projection of a pair hole, stated at `NonDet.hole` as the lift writes it: the walks of the
generator rewrite with it before they take the term apart (`Cleap.Meta.projectionLemmas`). -/
@[simp] theorem fstP_hole (i : ID) : fstP (NonDet.hole i : Prod.L α β) = NonDet.hole (.arg 0 i) := rfl
omit [NonDet α] in
@[simp] theorem sndP_hole (i : ID) : sndP (NonDet.hole i : Prod.L α β) = NonDet.hole (.arg 1 i) := rfl
omit [NonDet β] in
@[simp] theorem fstP_mk (x : α) (y : β) : fstP (Prod.L.mk x y) = x := rfl
omit [NonDet α] in
@[simp] theorem sndP_mk (x : α) (y : β) : sndP (Prod.L.mk x y) = y := rfl

/-! ## The open projection, in a result (step G8.1)

doc/TASK-G8.md H2, H3; Fable's ruling on G8 (option A). `(p.1, y)` with `p` bound to `free` reads
the field of `p` in a **result**, where the structural `fstP` is not good (its field hole is in no
scope). The open projection narrows the pair's sole constructor and returns the field hole inside
the choice: the decision `(i, 2)` brings the field into scope, and no field is demanded (H3). It is
the hole case of `narrow i fstP` with the dead alternatives dropped (`fstO_hole_narrow` relates
them). The arity list `[2]` is the product's `TypeCode.sole` (`fstO_arity_sole`).

The lift reads `Prod.fst x` as `fstO x` wherever a value stands (step G17.1; step G8.1 had it for `x` bound
directly to `free`)
(`Cleap.Meta.LiftOwner.resultProjections`); in an `atom!` operand it keeps `fstP`. The two are
never rewritten into each other.

**What is and is not claimed for a pair with undefined parts** (step G9.5, doc/TASK-G9.md D8). Narrowing the
sole constructor demands nothing, so the open projection identifies an undefined pair with the pair
of two undefined fields: both project to an undefined field. The claims built on it are about
**total** results only (the graph's domain): the source can return a total result from a pair whose
unused field is undefined (`Cleap.Bridge.G8Tests.t2_partial`). An undefined pair and a known pair of
two undefined fields are **not** claimed interchangeable: the source's information order separates
them (`Cleap.Bridge.G9Observe.c5_separates`), and no public observation of an undefined part is admitted. -/

/-- **The first open projection**: a pair hole is narrowed (its sole constructor, arity 2) and the
first field hole returned under the decision. -/
def fstO : Prod.L α β → α
  | .mk x _ => x
  | .choice i ars alts => NonDet.choice i ars fun k => fstO (alts k)
  | .guard g c x => NonDet.guard g c (fstO x)
  | .fail => NonDet.fail
  | .cut => NonDet.cut
  | .hole i => NonDet.choice i [2] fun _ => NonDet.hole (.arg 0 i)

/-- **The second open projection**. -/
def sndO : Prod.L α β → β
  | .mk _ y => y
  | .choice i ars alts => NonDet.choice i ars fun k => sndO (alts k)
  | .guard g c x => NonDet.guard g c (sndO x)
  | .fail => NonDet.fail
  | .cut => NonDet.cut
  | .hole i => NonDet.choice i [2] fun _ => NonDet.hole (.arg 1 i)

omit [NonDet β] in
theorem fstO_hole_eq (i : ID) :
    fstO (NonDet.hole i : Prod.L α β) = NonDet.choice i [2] fun _ => NonDet.hole (.arg 0 i) := rfl
omit [NonDet α] in
theorem sndO_hole_eq (i : ID) :
    sndO (NonDet.hole i : Prod.L α β) = NonDet.choice i [2] fun _ => NonDet.hole (.arg 1 i) := rfl
omit [NonDet β] in
@[simp] theorem fstO_mk (x : α) (y : β) : fstO (Prod.L.mk x y) = x := rfl
omit [NonDet α] in
@[simp] theorem sndO_mk (x : α) (y : β) : sndO (Prod.L.mk x y) = y := rfl

/-- The open projection of a hole against narrowing with `fstP`: both choose at `i` with arity
list `[2]`, and agree on the one alternative it offers (alternative 0, the first field hole);
`narrow` has a dead `fail` beyond it, which `fstO` leaves out (Fable's ruling on G8). -/
theorem narrow_fstP (i : ID) :
    (Prod.L.narrow i (fstP (α := α) (β := β)) : α) = NonDet.choice i [2] (fun j => match j with
      | 0 => NonDet.hole (.arg 0 i)
      | _ + 1 => NonDet.fail) := by
  simp only [Prod.L.narrow]; congr 1; funext j; cases j <;> rfl

/-- The arity list of the open projection is the product's sole constructor's arity, the decision
that `preparePost` takes for an undecided pair (`TypeCode.sole`). -/
theorem fstO_arity_sole (s t : TypeCode) : TypeCode.sole (.prod s t) = some 2 := rfl

end Prod.L

/-! ## The walkers' rules for an open projection of a hole (step G8.1)

One rule per walk, stated at a hole (a variable bound directly to `free`); the rules for every pair are
below (step G17.1). The goodness rule for every good pair (`fstO_good`): the open projection is good
wherever its argument is, which `fstP` is not. -/

namespace Prod.L

open KicsLean

section Good

variable {α β : Type} [NonDet α] [NonDet β] [ScopeShape α] [ScopeShape β]
  [Cleap.HoleSW α] [Cleap.HoleSW β]

omit [NonDet β] [ScopeShape β] [Cleap.HoleSW β] in
theorem fstO_hole_good {Γ : Scope} {i : ID} (hi : InScope Γ i) :
    GoodS Γ (fstO (NonDet.hole i : Prod.L α β)) := by
  refine GoodS.choice hi fun k a h => ?_
  match k, h with
  | 0, h =>
    cases h
    exact Cleap.HoleSW.hole_sw ⟨InScope.mono (Scope.Sub.choice Γ _) hi, 2, List.mem_cons_self,
      by decide⟩

omit [NonDet α] [ScopeShape α] [Cleap.HoleSW α] in
theorem sndO_hole_good {Γ : Scope} {i : ID} (hi : InScope Γ i) :
    GoodS Γ (sndO (NonDet.hole i : Prod.L α β)) := by
  refine GoodS.choice hi fun k a h => ?_
  match k, h with
  | 0, h =>
    cases h
    exact Cleap.HoleSW.hole_sw ⟨InScope.mono (Scope.Sub.choice Γ _) hi, 2, List.mem_cons_self,
      by decide⟩

omit [Cleap.HoleSW β] in
/-- **The open projection is good wherever its argument is** (Fable's ruling on G8): the
compositional rule that `fstP` lacks (P11's ruling 1). -/
theorem fstO_good {Γ : Scope} {p : Prod.L α β} (h : GoodS Γ p) : GoodS Γ (fstO p) := by
  change Prod.L.SW GuardOK Γ p at h
  induction h with
  | mk ha _ => exact ha
  | choice hi _ ih => exact GoodS.choice hi fun k a h => ih k a h
  | fail => exact GoodS.fail
  | hole hi => exact fstO_hole_good hi
  | guard hc _ ih => exact GoodS.guard hc ih
  | cut => exact GoodS.cut

omit [Cleap.HoleSW α] in
/-- The second projection's compositional rule. -/
theorem sndO_good {Γ : Scope} {p : Prod.L α β} (h : GoodS Γ p) : GoodS Γ (sndO p) := by
  change Prod.L.SW GuardOK Γ p at h
  induction h with
  | mk _ hb => exact hb
  | choice hi _ ih => exact GoodS.choice hi fun k a h => ih k a h
  | fail => exact GoodS.fail
  | hole hi => exact sndO_hole_good hi
  | guard hc _ ih => exact GoodS.guard hc ih
  | cut => exact GoodS.cut

end Good

section Alts

variable {α β : Type} [NonDet α] [NonDet β] [AltShape α]

omit [NonDet β] in
/-- One alternative. -/
theorem fstO_hole_aw {A : Nat} (hA : 2 ≤ A) {i : ID} :
    AltShape.AW A (fstO (NonDet.hole i : Prod.L α β)) :=
  AltShape.choice (Nat.le_trans (by decide) hA) fun _ _ => AltShape.hole

end Alts

section Alts2

variable {α β : Type} [NonDet α] [NonDet β] [AltShape β]

omit [NonDet α] in
theorem sndO_hole_aw {A : Nat} (hA : 2 ≤ A) {i : ID} :
    AltShape.AW A (sndO (NonDet.hole i : Prod.L α β)) :=
  AltShape.choice (Nat.le_trans (by decide) hA) fun _ _ => AltShape.hole

end Alts2

section Typed

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [TypedShape α α'] [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β'] [TypedShape β β']

omit [TypedShape β β'] in
/-- A hole of the product type code: the decision is the sole constructor, the field hole typed. -/
theorem fstO_hole_typed {Γ : TypingCtx} {i : ID}
    (hi : typeCodeOf Γ i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    TermTyping.Typed Γ (fstO (NonDet.hole i : Prod.L α β)) := by
  apply TypedShape.choice_typed
  · intro j a h
    cases j with
    | zero => cases h; unfold CtorOK; rw [hi]; exact ⟨_, rfl, rfl⟩
    | succ j => cases h
  · intro _
    exact TermTyping.hole_typed (by rw [typeCodeOf_arg, hi]; rfl)

omit [TypedShape α α'] in
theorem sndO_hole_typed {Γ : TypingCtx} {i : ID}
    (hi : typeCodeOf Γ i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    TermTyping.Typed Γ (sndO (NonDet.hole i : Prod.L α β)) := by
  apply TypedShape.choice_typed
  · intro j a h
    cases j with
    | zero => cases h; unfold CtorOK; rw [hi]; exact ⟨_, rfl, rfl⟩
    | succ j => cases h
  · intro _
    exact TermTyping.hole_typed (by rw [typeCodeOf_arg, hi]; rfl)

end Typed

/-! ## The open projection of any pair (step G17.1)

The lift applies an open projection to every pair variable, so each walk has the compositional rule: the projection has
what its argument has. The rules at a hole stay in front of these in the walks. -/

section Compositional

variable {α β : Type}

theorem fstO_mono [NonDet α] [ApproxOrder α] [ApproxRefl α] [MonoTarget α] [ApproxOrder β] {p p' : Prod.L α β}
    (h : ApproxOrder.le p p') : ApproxOrder.le (fstO p) (fstO p') := by
  change Prod.L.Approx p p' at h
  induction h with
  | cut _ => exact MonoTarget.cut_le _
  | mk ha _ => exact ha
  | choice _ ih => exact MonoTarget.choice_le ih
  | fail => exact MonoTarget.fail_le
  | hole _ => exact ApproxRefl.refl _
  | guard _ ih => exact MonoTarget.guard_le ih

theorem sndO_mono [NonDet β] [ApproxOrder β] [ApproxRefl β] [MonoTarget β] [ApproxOrder α] {p p' : Prod.L α β}
    (h : ApproxOrder.le p p') : ApproxOrder.le (sndO p) (sndO p') := by
  change Prod.L.Approx p p' at h
  induction h with
  | cut _ => exact MonoTarget.cut_le _
  | mk _ hb => exact hb
  | choice _ ih => exact MonoTarget.choice_le ih
  | fail => exact MonoTarget.fail_le
  | hole _ => exact ApproxRefl.refl _
  | guard _ ih => exact MonoTarget.guard_le ih

theorem fstO_aw [NonDet α] [NonDet β] [AltShape α] [AltShape β] {A : Nat} (hA : 2 ≤ A) {p : Prod.L α β}
    (h : AltShape.AW A p) : AltShape.AW A (fstO p) := by
  change Prod.L.AW A p at h
  induction h with
  | mk ha _ => exact ha
  | choice hl _ ih => exact AltShape.choice hl ih
  | fail => exact AltShape.fail
  | hole => exact fstO_hole_aw hA
  | guard _ ih => exact AltShape.guard ih
  | cut => exact AltShape.cut

theorem sndO_aw [NonDet α] [NonDet β] [AltShape α] [AltShape β] {A : Nat} (hA : 2 ≤ A) {p : Prod.L α β}
    (h : AltShape.AW A p) : AltShape.AW A (sndO p) := by
  change Prod.L.AW A p at h
  induction h with
  | mk _ hb => exact hb
  | choice hl _ ih => exact AltShape.choice hl ih
  | fail => exact AltShape.fail
  | hole => exact sndO_hole_aw hA
  | guard _ ih => exact AltShape.guard ih
  | cut => exact AltShape.cut

variable {α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α'] [NonDet β] [Normalize β]
  [Semantics β β'] [TermTyping β β']

theorem fstO_typed [TypedShape α α'] {Γ : TypingCtx} {p : Prod.L α β} (h : Prod.L.TY Γ p) :
    TermTyping.Typed Γ (fstO p) := by
  induction h with
  | mk ha _ => exact ha
  | choice hc _ ih => exact TypedShape.choice_typed hc ih
  | fail => exact TypedShape.fail_typed
  | hole hi => exact fstO_hole_typed hi
  | guard hc _ ih => exact TypedShape.guard_typed hc ih
  | cut => exact TypedShape.cut_typed

theorem sndO_typed [TypedShape β β'] {Γ : TypingCtx} {p : Prod.L α β} (h : Prod.L.TY Γ p) :
    TermTyping.Typed Γ (sndO p) := by
  induction h with
  | mk _ hb => exact hb
  | choice hc _ ih => exact TypedShape.choice_typed hc ih
  | fail => exact TypedShape.fail_typed
  | hole hi => exact sndO_hole_typed hi
  | guard hc _ ih => exact TypedShape.guard_typed hc ih
  | cut => exact TypedShape.cut_typed

end Compositional

end Prod.L
