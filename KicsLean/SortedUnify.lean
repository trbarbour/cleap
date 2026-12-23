import KicsLean.SortedSearch
import KicsLean.Lifted
theorem CleapLibraryModule.KicsLean.SortedUnify.runtime : True := trivial

/-!
# KicsLean.SortedUnify: `=:=` of typed terms is typed (step N2d)

doc/REVIEW-63-79.md §1 asks for evidence that a generated program uses its typing context
correctly; doc/reports/REPORT-N2.md §4 and §6. The binding guard that unification emits is the
one place where a typed program makes decisions of its own. This module proves that unifying
two typed terms gives a typed `Bool.L`: every collected binding fits its ID (`BindOK`, Y3), so
the emitted guard satisfies `ConstraintOK`.

The proofs follow the shape of `unifyK_good` (`KicsLean.Goodness`), without scope. Bindings
are collected in continuation-passing style, so the statements carry a typed continuation
(`KTyped`): one that, given bindings that fit, returns a typed result.
-/

namespace KicsLean

/-- A continuation of unification that, given bindings that fit `Γ`, returns a typed result. -/
def KTyped (Γ : TypingCtx) (k : UnifyK) : Prop :=
  ∀ bs : Binds, (∀ b ∈ bs, BindOK Γ b) → Bool.L.Typed Γ (k bs)

/-- The top continuation: the collected bindings become one typed guard. -/
theorem unify.done_typed {Γ : TypingCtx} (g : ID) : KTyped Γ (unify.done g) := by
  intro bs hbs
  match bs, hbs with
  | [], _ => exact .true
  | b :: bs, hbs =>
    exact .guard (fun x hx => hbs x (List.mem_reverse.mp hx)) .true

/-- A constructor of `nat` fits a number ID. -/
theorem ctorOK_nat {Γ : TypingCtx} {i : ID} (hs : typeCodeOf Γ i = some .nat) {k a : Nat}
    (h : nth TypeCode.nat.ctors k = some [] ∧ a = 0 ∨ nth TypeCode.nat.ctors k = some [.nat] ∧ a = 1) :
    BindOK Γ (i, .ctor k a) := by
  show CtorOK Γ i k a
  unfold CtorOK
  rw [hs]
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨[], h, rfl⟩
  · exact ⟨[.nat], h, rfl⟩

/-- A constructor of `bool` fits a Boolean ID. -/
theorem ctorOK_bool {Γ : TypingCtx} {i : ID} (hs : typeCodeOf Γ i = some .bool) {k : Nat}
    (h : nth TypeCode.bool.ctors k = some []) : BindOK Γ (i, .ctor k 0) := by
  show CtorOK Γ i k 0
  unfold CtorOK
  rw [hs]
  exact ⟨[], h, rfl⟩

/-- Two IDs of one type code may be aliased. -/
theorem aliasOK_of {Γ : TypingCtx} {i j : ID} {s : TypeCode} (hi : typeCodeOf Γ i = some s)
    (hj : typeCodeOf Γ j = some s) : BindOK Γ (i, .alias j) :=
  ⟨s, hi, hj⟩

theorem cons_ok {Γ : TypingCtx} {b : ID × Decision} {bs : Binds} (hb : BindOK Γ b)
    (hbs : ∀ x ∈ bs, BindOK Γ x) : ∀ x ∈ b :: bs, BindOK Γ x := by
  intro x hx
  cases hx with
  | head => exact hb
  | tail _ h => exact hbs x h

namespace N.L

theorem bindK_typed {Γ : TypingCtx} {k : UnifyK} (hk : KTyped Γ k) :
    ∀ {b : N.L}, N.L.Typed Γ b → ∀ {i : ID}, typeCodeOf Γ i = some .nat → ∀ {bs : Binds},
      (∀ x ∈ bs, BindOK Γ x) → Bool.L.Typed Γ (bindK i b bs k) := by
  intro b hb
  induction hb with
  | zero => intro i hi bs hbs; exact hk _ (cons_ok (ctorOK_nat hi (.inl ⟨rfl, rfl⟩)) hbs)
  | succ _ ih =>
    intro i hi bs hbs
    exact ih (i := i.child 0) (by show (typeCodeOf Γ i).bind (·.field 0) = _; rw [hi]; rfl)
      (cons_ok (ctorOK_nat hi (.inr ⟨rfl, rfl⟩)) hbs)
  | choice hok _ ih => intro i hi bs hbs; exact .choice hok fun q => ih q hi hbs
  | fail => intro _ _ _ _; exact .fail
  | @hole j hj =>
    intro i hi bs hbs
    show Bool.L.Typed Γ (if i = j then k bs else k ((i, .alias j) :: bs))
    split
    · exact hk _ hbs
    · exact hk _ (cons_ok (aliasOK_of hi hj) hbs)
  | guard hc _ ih => intro i hi bs hbs; exact .guard hc (ih hi hbs)
  | cut => intro _ _ _ _; exact .cut

theorem unifyZero_typed {Γ : TypingCtx} {k : UnifyK} (hk : KTyped Γ k) :
    ∀ {b : N.L}, N.L.Typed Γ b → ∀ {bs : Binds}, (∀ x ∈ bs, BindOK Γ x) →
      Bool.L.Typed Γ (unifyZero b bs k) := by
  intro b hb
  induction hb with
  | zero => intro bs hbs; exact hk _ hbs
  | succ _ _ => intro _ _; exact .fail
  | choice hok _ ih => intro bs hbs; exact .choice hok fun q => ih q hbs
  | fail => intro _ _; exact .fail
  | hole hj => intro bs hbs; exact hk _ (cons_ok (ctorOK_nat hj (.inl ⟨rfl, rfl⟩)) hbs)
  | guard hc _ ih => intro bs hbs; exact .guard hc (ih hbs)
  | cut => intro _ _; exact .cut

theorem unifySucc_typed {Γ : TypingCtx} {k : UnifyK} (hk : KTyped Γ k)
    {rec : N.L → Binds → UnifyK → Bool.L} {a : N.L}
    (hrec : ∀ {b : N.L}, N.L.Typed Γ b → ∀ {bs : Binds}, (∀ x ∈ bs, BindOK Γ x) →
      Bool.L.Typed Γ (rec b bs k)) (ha : N.L.Typed Γ a) :
    ∀ {b : N.L}, N.L.Typed Γ b → ∀ {bs : Binds}, (∀ x ∈ bs, BindOK Γ x) →
      Bool.L.Typed Γ (unifySucc rec a b bs k) := by
  intro b hb
  induction hb with
  | zero => intro _ _; exact .fail
  | succ hb' _ => intro bs hbs; exact hrec hb' hbs
  | choice hok _ ih => intro bs hbs; exact .choice hok fun q => ih q hbs
  | fail => intro _ _; exact .fail
  | hole hj => intro bs hbs; exact bindK_typed hk (.succ ha) hj hbs
  | guard hc _ ih => intro bs hbs; exact .guard hc (ih hbs)
  | cut => intro _ _; exact .cut

theorem unifyK_typed {Γ : TypingCtx} :
    ∀ {a : N.L}, N.L.Typed Γ a → ∀ {b : N.L}, N.L.Typed Γ b → ∀ {k : UnifyK}, KTyped Γ k →
      ∀ {bs : Binds}, (∀ x ∈ bs, BindOK Γ x) → Bool.L.Typed Γ (unifyK a b bs k) := by
  intro a ha
  induction ha with
  | zero => intro b hb k hk bs hbs; exact unifyZero_typed hk hb hbs
  | succ ha' ih =>
    intro b hb k hk bs hbs
    exact unifySucc_typed hk (fun {_} hb' {_} hbs' => ih hb' hk hbs') ha' hb hbs
  | choice hok _ ih => intro b hb k hk bs hbs; exact .choice hok fun q => ih q hb hk hbs
  | fail => intro _ _ _ _ _ _; exact .fail
  | hole hi => intro b hb k hk bs hbs; exact bindK_typed hk hb hi hbs
  | guard hc _ ih => intro b hb k hk bs hbs; exact .guard hc (ih hb hk hbs)
  | cut => intro _ _ _ _ _ _; exact .cut

/-- **`=:=` of typed numbers is typed.** -/
theorem unify_typed {Γ : TypingCtx} (s : Supply) {a b : N.L} (ha : N.L.Typed Γ a)
    (hb : N.L.Typed Γ b) : Bool.L.Typed Γ (unify s a b) :=
  unifyK_typed ha hb (unify.done_typed _) (fun _ h => nomatch h)

end N.L

namespace Bool.L

theorem bindK_typed {Γ : TypingCtx} {k : UnifyK} (hk : KTyped Γ k) :
    ∀ {b : Bool.L}, Bool.L.Typed Γ b → ∀ {i : ID}, typeCodeOf Γ i = some .bool → ∀ {bs : Binds},
      (∀ x ∈ bs, BindOK Γ x) → Bool.L.Typed Γ (bindK i b bs k) := by
  intro b hb
  induction hb with
  | false => intro i hi bs hbs; exact hk _ (cons_ok (ctorOK_bool hi rfl) hbs)
  | true => intro i hi bs hbs; exact hk _ (cons_ok (ctorOK_bool hi rfl) hbs)
  | choice hok _ ih => intro i hi bs hbs; exact .choice hok fun q => ih q hi hbs
  | fail => intro _ _ _ _; exact .fail
  | @hole j hj =>
    intro i hi bs hbs
    show Bool.L.Typed Γ (if i = j then k bs else k ((i, .alias j) :: bs))
    split
    · exact hk _ hbs
    · exact hk _ (cons_ok (aliasOK_of hi hj) hbs)
  | guard hc _ ih => intro i hi bs hbs; exact .guard hc (ih hi hbs)
  | cut => intro _ _ _ _; exact .cut

theorem unifyConst_typed {Γ : TypingCtx} {k : UnifyK} (hk : KTyped Γ k) {c : Nat}
    (hc : nth TypeCode.bool.ctors c = some []) :
    ∀ {b : Bool.L}, Bool.L.Typed Γ b → ∀ {bs : Binds}, (∀ x ∈ bs, BindOK Γ x) →
      Bool.L.Typed Γ (unifyConst c b bs k) := by
  intro b hb
  induction hb with
  | false =>
    intro bs hbs
    show Bool.L.Typed Γ (if c = 0 then k bs else .fail)
    split
    · exact hk _ hbs
    · exact .fail
  | true =>
    intro bs hbs
    show Bool.L.Typed Γ (if c = 1 then k bs else .fail)
    split
    · exact hk _ hbs
    · exact .fail
  | choice hok _ ih => intro bs hbs; exact .choice hok fun q => ih q hbs
  | fail => intro _ _; exact .fail
  | hole hj => intro bs hbs; exact hk _ (cons_ok (ctorOK_bool hj hc) hbs)
  | guard hc' _ ih => intro bs hbs; exact .guard hc' (ih hbs)
  | cut => intro _ _; exact .cut

theorem unifyK_typed {Γ : TypingCtx} :
    ∀ {a : Bool.L}, Bool.L.Typed Γ a → ∀ {b : Bool.L}, Bool.L.Typed Γ b → ∀ {k : UnifyK},
      KTyped Γ k → ∀ {bs : Binds}, (∀ x ∈ bs, BindOK Γ x) →
      Bool.L.Typed Γ (unifyK a b bs k) := by
  intro a ha
  induction ha with
  | false => intro b hb k hk bs hbs; exact unifyConst_typed hk rfl hb hbs
  | true => intro b hb k hk bs hbs; exact unifyConst_typed hk rfl hb hbs
  | choice hok _ ih => intro b hb k hk bs hbs; exact .choice hok fun q => ih q hb hk hbs
  | fail => intro _ _ _ _ _ _; exact .fail
  | hole hi => intro b hb k hk bs hbs; exact bindK_typed hk hb hi hbs
  | guard hc _ ih => intro b hb k hk bs hbs; exact .guard hc (ih hb hk hbs)
  | cut => intro _ _ _ _ _ _; exact .cut

/-- **`=:=` of typed Booleans is typed.** -/
theorem unify_typed {Γ : TypingCtx} (s : Supply) {a b : Bool.L} (ha : Bool.L.Typed Γ a)
    (hb : Bool.L.Typed Γ b) : Bool.L.Typed Γ (unify s a b) :=
  unifyK_typed ha hb (unify.done_typed _) (fun _ h => nomatch h)

end Bool.L

/-! ## `ensure` (`b &> x`) -/

/-- Narrowing a Boolean hole is a typed choice. -/
theorem choiceOK_bool {Γ : TypingCtx} {i : ID} (hi : typeCodeOf Γ i = some .bool) :
    ChoiceOK Γ i [0, 0] := by
  intro k a h
  show CtorOK Γ i k a
  unfold CtorOK
  rw [hi]
  match k, h with
  | 0, h => cases h; exact ⟨[], rfl, rfl⟩
  | 1, h => cases h; exact ⟨[], rfl, rfl⟩

theorem N.L.ensureG_typed {Γ : TypingCtx} {x : N.L} {k : Bool.L → N.L} (hx : N.L.Typed Γ x)
    (hk : ∀ {b : Bool.L}, Bool.L.Typed Γ b → N.L.Typed Γ (k b)) :
    ∀ {b : Bool.L}, Bool.L.Typed Γ b → N.L.Typed Γ (ensure.G x k b) := by
  intro b hb
  induction hb with
  | false => exact .fail
  | true => exact hx
  | choice hok _ ih => exact .choice hok ih
  | fail => exact .fail
  | hole hi =>
    refine .choice (choiceOK_bool hi) fun q => ?_
    match q with
    | 0 => exact hk .false
    | 1 => exact hk .true
    | _ + 2 => exact .fail
  | guard hc _ ih => exact .guard hc ih
  | cut => exact .cut

/-- **`b &> x` of a typed condition and a typed number is typed**, at every fuel. -/
theorem N.L.ensureL_typed {Γ : TypingCtx} {x : N.L} (hx : N.L.Typed Γ x) :
    ∀ (n : Nat) {b : Bool.L}, Bool.L.Typed Γ b → N.L.Typed Γ (ensure.L n b x)
  | 0, _, hb => N.L.ensureG_typed hx (fun _ => .cut) hb
  | n + 1, _, hb => N.L.ensureG_typed hx (fun hb' => N.L.ensureL_typed hx n hb') hb

/-- info: 'KicsLean.N.L.ensureL_typed' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.ensureL_typed

/-- info: 'KicsLean.N.L.unify_typed' depends on axioms: [propext] -/
#guard_msgs in #print axioms N.L.unify_typed
/-- info: 'KicsLean.Bool.L.unify_typed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Bool.L.unify_typed

end KicsLean
