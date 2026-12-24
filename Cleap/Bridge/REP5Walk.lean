import Cleap.Bridge.TraceCount
library_module bridge

/-!
# Cleap.Bridge.REP5Walk: what a client can do with a lifted value (step REP5.3)

doc/TASK-REP5.md; doc/DESIGN.md D24, D33, Q22. Step C6 reads a lifted value with a list of alternatives
(`walk`, `whole`). This module compares **two** lifted values by what a client can ask of them, one bit at a
time and in any order:

* a `Leaf` of a type is a bit in it, and `demand` asks for one; `demands` asks for several, one after another;
* `SimVal N I x y`: from any two maps related by `I`, a demand of the same bit takes the same alternatives, ends
  with the same bit, and leaves maps related by `I`; or both wait, at choices related by `N`;
* `Ends`: what a finished reading used, and that the same reading is there for nothing from then on.

That every program of the language keeps this relation is `tr_sim` in `Cleap/Bridge/REP5Client.lean`. A pair's
constructor is no observation of its own: a program of the language gets to it only on the way to a bit.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## The bits of a type -/

/-- A bit in a value of the type `a`: which projections lead there, the outermost first. -/
inductive Leaf : Ty → Type where
  | bit : Leaf .bit
  | fst {a b : Ty} (l : Leaf a) : Leaf (.pair a b)
  | snd {a b : Ty} (l : Leaf b) : Leaf (.pair a b)
  deriving DecidableEq, Repr

/-- The leftmost bit. -/
def Leaf.first : (a : Ty) → Leaf a
  | .bit => .bit
  | .pair a _ => .fst (Leaf.first a)

/-- From an evaluated constructor to a bit. -/
def under : {a : Ty} → Leaf a → Head a → DecisionMap → List Bool → Walk Bool
  | _, .bit, b, D, ks => .ok b D ks
  | .pair a _, .fst l, y, D, ks => (walk a y.1 D ks).bind (under l)
  | .pair _ b, .snd l, y, D, ks => (walk b y.2 D ks).bind (under l)

/-- **A demand of one bit.** -/
def demand {a : Ty} (l : Leaf a) (x : L a) (D : DecisionMap) (ks : List Bool) : Walk Bool :=
  (walk a x D ks).bind (under l)

/-- **Demands of several bits, one after another**, all of one value. -/
def demands {a : Ty} : List (Leaf a) → L a → DecisionMap → List Bool → Walk (List Bool)
  | [], _, D, ks => .ok [] D ks
  | l :: ls, x, D, ks => (demand l x D ks).bind fun v D ks =>
      (demands ls x D ks).bind fun vs D ks => .ok (v :: vs) D ks

/-! ## What a finished reading says -/

/-- After a reading with a result: which alternatives it used, whatever follows them; and that the map has all
that it needs, so the next reading of the same thing uses none. -/
structure Ends {β : Type} (o : DecisionMap → List Bool → Walk β) (D : DecisionMap) (ks : List Bool) (y : β)
    (D' : DecisionMap) (ks' : List Bool) : Prop where
  used : ∃ u, ks = u ++ ks' ∧ ∀ more, o D (u ++ more) = .ok y D' more
  ext : Ext D D'
  settled : ∀ E, Ext D' E → ∀ more, o E more = .ok y E more

theorem Ends.atChoice {β : Type} {i : ID} {ars : List Nat} {go : Nat → DecisionMap → List Bool → Walk β}
    {D D' : DecisionMap} {ks ks' : List Bool} {y : β}
    (hgo : ∀ k D ks, go k D ks = .ok y D' ks' → Ends (go k) D ks y D' ks')
    (h : atChoice i ars D ks go = .ok y D' ks') :
    Ends (fun D ks => Trace.atChoice i ars D ks go) D ks y D' ks' := by
  unfold Trace.atChoice at h
  cases hl : D.lookup i with
  | some d =>
    rw [hl] at h
    dsimp only at h
    cases hp : d.pick ars with
    | none => rw [hp] at h; cases h
    | some k =>
      rw [hp] at h
      obtain ⟨⟨u, hu, hm⟩, hD, hs⟩ := hgo k D ks h
      refine ⟨⟨u, hu, fun m => ?_⟩, hD, fun E hE m => ?_⟩
      · simp only [Trace.atChoice, hl, hp]; exact hm m
      · simp only [Trace.atChoice, hE _ _ (hD _ _ hl), hp]; exact hs E hE m
  | none =>
    rw [hl] at h
    dsimp only at h
    cases ht : isTwo ars with
    | false => rw [ht] at h; cases h
    | true =>
      rw [ht] at h
      cases ks with
      | nil => cases h
      | cons k ks =>
        obtain ⟨⟨u, hu, hm⟩, hD, hs⟩ := hgo _ _ _ h
        have hk : D'.lookup i = some (dec k) := hD _ _ (Grows.lookup_cons_self ..)
        refine ⟨⟨k :: u, by rw [hu]; rfl, fun m => ?_⟩, (Ext.cons hl _).trans hD, fun E hE m => ?_⟩
        · simp only [Trace.atChoice, hl, ht, List.cons_append]; exact hm m
        · simp only [Trace.atChoice, hE _ _ hk, isTwo_eq ht, pick_dec]; exact hs E hE m

theorem Ends.of_ok {β : Type} {y z : β} {D D' : DecisionMap} {ks ks' : List Bool}
    (h : (.ok z D ks : Walk β) = .ok y D' ks') : Ends (fun D ks => .ok z D ks) D ks y D' ks' := by
  cases h
  exact ⟨⟨[], rfl, fun _ => rfl⟩, Ext.refl _, fun _ _ _ => rfl⟩

/-- One reading after another. -/
theorem Ends.bind {β γ : Type} {o : DecisionMap → List Bool → Walk β}
    {f : β → DecisionMap → List Bool → Walk γ} {D D' : DecisionMap} {ks ks' : List Bool} {z : γ}
    (ho : ∀ {y D₁ ks₁}, o D ks = .ok y D₁ ks₁ → Ends o D ks y D₁ ks₁)
    (hf : ∀ {y D₁ ks₁}, f y D₁ ks₁ = .ok z D' ks' → Ends (f y) D₁ ks₁ z D' ks')
    (h : (o D ks).bind f = .ok z D' ks') : Ends (fun D ks => (o D ks).bind f) D ks z D' ks' := by
  cases hr : o D ks with
  | ok y D₁ ks₁ =>
    rw [hr] at h
    obtain ⟨⟨u, hu, hm⟩, hD, hs⟩ := ho hr
    obtain ⟨⟨u', hu', hm'⟩, hD', hs'⟩ := hf h
    refine ⟨⟨u ++ u', by rw [hu, hu', List.append_assoc], fun m => ?_⟩, hD.trans hD', fun E hE m => ?_⟩
    · simp only [List.append_assoc, hm, Walk.bind]; exact hm' m
    · simp only [hs E (hD'.trans hE), Walk.bind]; exact hs' E hE m
  | need i => rw [hr] at h; cases h
  | bad => rw [hr] at h; cases h

theorem walkBit_ends : ∀ (x : Bool.L) {D D' : DecisionMap} {ks ks' : List Bool} {y : Bool},
    walkBit x D ks = .ok y D' ks' → Ends (walkBit x) D ks y D' ks'
  | .false, _, _, _, _, _, h => .of_ok h
  | .true, _, _, _, _, _, h => .of_ok h
  | .choice _ _ alts, _, _, _, _, _, h => .atChoice (fun k _ _ => walkBit_ends (alts k)) h
  | .fail, _, _, _, _, _, h => nomatch h
  | .hole _, _, _, _, _, _, h => nomatch h
  | .guard _ _ _, _, _, _, _, _, h => nomatch h
  | .cut, _, _, _, _, _, h => nomatch h

theorem walkPair_ends {α β : Type} : ∀ (x : Pair.L α β) {D D' : DecisionMap} {ks ks' : List Bool} {y : α × β},
    walkPair x D ks = .ok y D' ks' → Ends (walkPair x) D ks y D' ks'
  | .mk _ _, _, _, _, _, _, h => .of_ok h
  | .choice _ _ alts, _, _, _, _, _, h => .atChoice (fun k _ _ => walkPair_ends (alts k)) h
  | .fail, _, _, _, _, _, h => nomatch h
  | .hole _, _, _, _, _, _, h => nomatch h
  | .guard _ _ _, _, _, _, _, _, h => nomatch h
  | .cut, _, _, _, _, _, h => nomatch h

theorem walk_ends : (a : Ty) → (x : L a) → {D D' : DecisionMap} → {ks ks' : List Bool} → {y : Head a} →
    walk a x D ks = .ok y D' ks' → Ends (walk a x) D ks y D' ks'
  | .bit, x, _, _, _, _, _, h => walkBit_ends x h
  | .pair _ _, x, _, _, _, _, _, h => walkPair_ends x h

theorem under_ends : {a : Ty} → (l : Leaf a) → (y : Head a) → {D D' : DecisionMap} → {ks ks' : List Bool} →
    {v : Bool} → under l y D ks = .ok v D' ks' → Ends (under l y) D ks v D' ks'
  | _, .bit, _, _, _, _, _, _, h => .of_ok h
  | .pair a _, .fst l, y, _, _, _, _, _, h => .bind (o := walk a y.1) (walk_ends a _) (under_ends l _) h
  | .pair _ b, .snd l, y, _, _, _, _, _, h => .bind (o := walk b y.2) (walk_ends b _) (under_ends l _) h

/-- **A bit that has been read stays, and is read again for nothing.** -/
theorem demand_ends {a : Ty} (l : Leaf a) (x : L a) {D D' : DecisionMap} {ks ks' : List Bool} {v : Bool}
    (h : demand l x D ks = .ok v D' ks') : Ends (demand l x) D ks v D' ks' :=
  .bind (o := walk a x) (walk_ends a x) (under_ends l _) h

/-! ## The operations of the language, asked for a bit -/

section Ops

variable {a b : Ty}

theorem demand_choice (l : Leaf a) (i : ID) (ars : List Nat) (alts : Nat → L a) (D : DecisionMap)
    (ks : List Bool) : demand l (NonDet.choice i ars alts) D ks =
      atChoice i ars D ks fun k => demand l (alts k) := by
  unfold demand
  rw [walk_choice, atChoice_bind]

theorem demand_bit (x : L .bit) (D : DecisionMap) (ks : List Bool) : demand .bit x D ks = walkBit x D ks := by
  show (walkBit x D ks).bind _ = _
  cases walkBit x D ks <;> rfl

theorem demand_ite (l : Leaf a) (lvl : Nat) (e₀ e₁ : Unit → L a) (c : L .bit) (D : DecisionMap) (ks : List Bool)
    (h : demand .bit c D ks ≠ .bad) : demand l (iteL lvl e₀ e₁ c) D ks = (demand .bit c D ks).bind fun
      | false => demand l (e₀ ())
      | true => demand l (e₁ ()) := by
  rw [demand_bit] at h ⊢
  unfold demand
  rw [walk_ite _ _ _ _ _ _ h, Walk.bind_assoc]
  exact congrArg _ (funext fun | false => rfl | true => rfl)

theorem bind_not_bad {α β : Type} {r : Walk α} {f : α → DecisionMap → List Bool → Walk β}
    (h : r.bind f ≠ .bad) : r ≠ .bad := fun e => h (by rw [e]; rfl)

theorem demand_fst (l : Leaf a) (lvl : Nat) (p : L (.pair a b)) (D : DecisionMap) (ks : List Bool)
    (h : demand (.fst (b := b) l) p D ks ≠ .bad) :
    demand l (fst.L lvl (show Pair.L (L a) (L b) from p)) D ks = demand (.fst (b := b) l) p D ks := by
  unfold demand at h ⊢
  rw [walk_fst lvl _ D ks (bind_not_bad h), Walk.bind_assoc]
  rfl

theorem demand_snd (l : Leaf b) (lvl : Nat) (p : L (.pair a b)) (D : DecisionMap) (ks : List Bool)
    (h : demand (.snd (a := a) l) p D ks ≠ .bad) :
    demand l (sndL lvl (show Pair.L (L a) (L b) from p)) D ks = demand (.snd (a := a) l) p D ks := by
  unfold demand at h ⊢
  rw [walk_snd lvl _ D ks (bind_not_bad h), Walk.bind_assoc]
  rfl

end Ops

/-! ## Two readings that go together -/

/-- Both have a result, with the same alternatives left and `Q` for the rest; or both wait, at choices that `N`
relates. Neither has an error. -/
def Like {α β : Type} (N : ID → ID → Prop) (Q : α → DecisionMap → β → DecisionMap → Prop) :
    Walk α → Walk β → Prop
  | .ok x D ks, .ok y E js => ks = js ∧ Q x D y E
  | .need i, .need j => N i j
  | _, _ => False

section Like

variable {α β γ δ : Type} {N : ID → ID → Prop} {Q : α → DecisionMap → β → DecisionMap → Prop}
  {R : γ → DecisionMap → δ → DecisionMap → Prop} {r : Walk α} {r' : Walk β}

theorem Like.bind {f : α → DecisionMap → List Bool → Walk γ} {f' : β → DecisionMap → List Bool → Walk δ}
    (h : Like N Q r r') (hf : ∀ x D y E ks, Q x D y E → Like N R (f x D ks) (f' y E ks)) :
    Like N R (r.bind f) (r'.bind f') := by
  cases r <;> cases r' <;> first | exact h.elim | exact h | skip
  obtain ⟨rfl, h⟩ := h
  exact hf _ _ _ _ _ h

theorem Like.imp {Q' : α → DecisionMap → β → DecisionMap → Prop} (h : Like N Q r r')
    (hQ : ∀ x D y E, Q x D y E → Q' x D y E) : Like N Q' r r' := by
  cases r <;> cases r' <;> first | exact h.elim | exact h | exact ⟨h.1, hQ _ _ _ _ h.2⟩

theorem Like.left (h : Like N Q r r') : r ≠ .bad := by rintro rfl; cases r' <;> exact h
theorem Like.right (h : Like N Q r r') : r' ≠ .bad := by rintro rfl; cases r <;> exact h

theorem Like.symm (h : Like N Q r r') : Like (fun i j => N j i) (fun y E x D => Q x D y E) r' r := by
  cases r <;> cases r' <;> first | exact h.elim | exact h | exact ⟨h.1.symm, h.2⟩

end Like

section Sim

variable (N : ID → ID → Prop) (I : DecisionMap → DecisionMap → Prop)

/-- **Two values of which a client gets the same**, one bit at a time: at any two maps that `I` relates. -/
def SimVal (a : Ty) (x y : L a) : Prop :=
  ∀ (l : Leaf a) (D E : DecisionMap), I D E → ∀ ks,
    Like N (fun v D v' E => v = v' ∧ I D E) (demand l x D ks) (demand l y E ks)

variable {N I} {a b : Ty}

theorem SimVal.demands {x y : L a} (h : SimVal N I a x y) : ∀ (ls : List (Leaf a)) {D E : DecisionMap}, I D E →
    ∀ ks, Like N (fun v D v' E => v = v' ∧ I D E) (demands ls x D ks) (demands ls y E ks)
  | [], _, _, hI, _ => ⟨rfl, rfl, hI⟩
  | l :: ls, D, E, hI, ks => (h l D E hI ks).bind fun v D v' E ks ⟨hv, hI⟩ => by
    cases hv
    exact (h.demands ls hI ks).bind fun _ _ _ _ _ ⟨hv, hI⟩ => ⟨rfl, congrArg _ hv, hI⟩

theorem SimVal.fst (n : Nat) {x y : L (.pair a b)} (h : SimVal N I (.pair a b) x y) :
    SimVal N I a (fst.L n (show Pair.L (L a) (L b) from x)) (fst.L n (show Pair.L (L a) (L b) from y)) :=
  fun l D E hI ks => by
    have h := h (.fst l) D E hI ks
    rw [demand_fst l n x D ks h.left, demand_fst l n y E ks h.right]
    exact h

theorem SimVal.snd (n : Nat) {x y : L (.pair a b)} (h : SimVal N I (.pair a b) x y) :
    SimVal N I b (sndL n (show Pair.L (L a) (L b) from x)) (sndL n (show Pair.L (L a) (L b) from y)) :=
  fun l D E hI ks => by
    have h := h (.snd l) D E hI ks
    rw [demand_snd l n x D ks h.left, demand_snd l n y E ks h.right]
    exact h

/-- The whole of a pair, from its projections. The constructor is there after the first bit, so the second
projection finds it for nothing. -/
theorem whole_pair (x : L (.pair a b)) (D : DecisionMap) (ks : List Bool) (h : walk (.pair a b) x D ks ≠ .bad) :
    whole (.pair a b) x D ks = (whole a (fst.L 0 (show Pair.L (L a) (L b) from x)) D ks).bind fun v D ks =>
      (whole b (sndL 0 (show Pair.L (L a) (L b) from x)) D ks).bind fun w D ks => .ok (v, w) D ks := by
  unfold whole
  rw [walk_fst 0 _ D ks h]
  show ((walk (.pair a b) x D ks).bind _) = ((walk (.pair a b) x D ks).bind _ |>.bind _).bind _
  cases hr : walk (.pair a b) x D ks with
  | need i => rfl
  | bad => rfl
  | ok y D₁ ks₁ =>
    obtain ⟨_, _, hs⟩ := walk_ends (.pair a b) x hr
    show ((walk a y.1 D₁ ks₁).bind (below a)).bind _ = ((walk a y.1 D₁ ks₁).bind (below a)).bind _
    cases hv : (walk a y.1 D₁ ks₁).bind (below a) with
    | need i => rfl
    | bad => rfl
    | ok v D₂ ks₂ =>
      have hD : Ext D₁ D₂ := whole_ext a y.1 hv
      have e : walkPair (show Pair.L (L a) (L b) from x) D₂ ks₂ = .ok y D₂ ks₂ := hs D₂ hD ks₂
      show _ = ((walk b (sndL 0 _) D₂ ks₂).bind (below b)).bind _
      rw [walk_snd 0 _ D₂ ks₂ (by rw [e]; nofun), e]
      rfl
where
  below_ext : ∀ (a : Ty) (y : Head a) {D D' : DecisionMap} {ks ks' : List Bool} {v : Val a},
      below a y D ks = .ok v D' ks' → Ext D D'
    | .bit, _, _, _, _, _, _, h => by cases h; exact Ext.refl _
    | .pair a b, (x, y), D, D', ks, ks', v, h => by
      change ((walk a x D ks).bind (below a)).bind _ = _ at h
      cases hv : (walk a x D ks).bind (below a) with
      | need i => rw [hv] at h; cases h
      | bad => rw [hv] at h; cases h
      | ok v D₁ ks₁ =>
        rw [hv] at h
        change ((walk b y D₁ ks₁).bind (below b)).bind _ = _ at h
        cases hw : (walk b y D₁ ks₁).bind (below b) with
        | need i => rw [hw] at h; cases h
        | bad => rw [hw] at h; cases h
        | ok w D₂ ks₂ =>
          rw [hw] at h
          cases h
          exact (whole_ext a x hv).trans (whole_ext b y hw)
  whole_ext : ∀ (a : Ty) (x : L a) {D D' : DecisionMap} {ks ks' : List Bool} {v : Val a},
      (walk a x D ks).bind (below a) = .ok v D' ks' → Ext D D'
    | a, x, D, D', ks, ks', v, h => by
      cases hr : walk a x D ks with
      | need i => rw [hr] at h; cases h
      | bad => rw [hr] at h; cases h
      | ok y D₁ ks₁ =>
        rw [hr] at h
        exact (walk_ends a x hr).ext.trans (below_ext a y h)

/-- **Then the whole values go together too.** -/
theorem SimVal.whole : ∀ {a : Ty} {x y : L a}, SimVal N I a x y → ∀ {D E : DecisionMap}, I D E → ∀ ks,
    Like N (fun v D v' E => v = v' ∧ I D E) (whole a x D ks) (whole a y E ks)
  | .bit, _, _, h, D, E, hI, ks => h .bit D E hI ks
  | .pair a b, x, y, h, D, E, hI, ks => by
    have hb := h (Leaf.first (.pair a b)) D E hI ks
    rw [whole_pair x D ks (bind_not_bad hb.left), whole_pair y E ks (bind_not_bad hb.right)]
    refine ((h.fst 0).whole hI ks).bind fun v D v' E ks ⟨hv, hI⟩ => ?_
    cases hv
    exact ((h.snd 0).whole hI ks).bind fun _ _ _ _ _ ⟨hv, hI⟩ => ⟨rfl, congrArg _ hv, hI⟩

end Sim

end Cleap.Trace.Obs
