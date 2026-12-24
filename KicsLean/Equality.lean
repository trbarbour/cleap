module

public import KicsLean.Lifted
public import KicsLean.Meaning
public theorem CleapLibraryModule.KicsLean.Equality.runtime : True := trivial

/-!
# KicsLean.Equality: `=:=` decides equality of its operands (REVIEW-3Y-2D-T2 §4.2)

`addBinds_spec` (Unification.lean) characterises the solutions of a binding list that the
unifier has already emitted, and `unify_good` (Goodness.lean) says that the unifier's result
is good. Neither connects the emitted bindings to the *operands*: a unifier that always
answered `true` would satisfy both. This module closes that gap for `N.L` and `Bool.L`
(D10, D22).

**The untyped meaning of a term.** `gsem σ t : Sem GTerm` evaluates a lifted term under the
valuation `σ` to a ground term, without decoding it: a hole `i` means `σ i`, whatever its
shape. `sem` is `gsem` followed by decoding (`N.L.sem_eq_gsem`), and decoding is injective
(`N.L.decode_inj`).

**Theorems.** For a coherent valuation `σ` (D10's argument holes agree with their parent):

* `N.L.unify_values`, `Bool.L.unify_values`: if both operands mean ground terms `x` and `y`,
  then `sem σ (a =:= b)` is `value true` when `x = y` and `fail` otherwise.
* `N.L.unify_true_iff`, `Bool.L.unify_true_iff`: `a =:= b` means `true` exactly when both
  operands mean the same ground term; it never means `false`
  (`N.L.unify_ne_false`, `Bool.L.unify_ne_false`).
* `N.L.unify_cut`, `Bool.L.unify_cut`: a cut result comes from a cut operand, so `=:=`
  itself never runs out of fuel (B8).
* `N.L.unify_sem`, `Bool.L.unify_sem`: the typed statement the review asked for. If
  `sem σ a = value x` and `sem σ b = value y` then `sem σ (a =:= b)` is `value true` exactly
  when `x = y`, and `fail` otherwise.

All of them follow from one lemma per unifier function on the continuation-passing form
(`UnifyOutcome`): with operands meaning `x` and `y`, either the unifier fails at once and
`x ≠ y`, or it calls its continuation with new bindings `new` (prepended to the list it was
given) such that `σ ⊨ new ↔ x = y`. If an operand has no value (it fails or is cut), the
continuation is never called: the result fails, or is cut by a cut operand.

**Why the typed statement needs value premises.** With `x = hole i` and a valuation giving
every ID the ill-typed term `app 1 []` (coherent, since every arity is 0), `x =:= x`
succeeds while `sem σ x` fails to decode (`N.L.selfUnify_illTyped`). So "success under a
coherent valuation implies both operands decode" is false; the untyped theorems state what
holds without decoding.

**What this module promises** (step I22.3, `doc/TASK-I22.md` N3, N4). The theorems above are the laws of `=:=`, whose
functions `KicsLean.Lifted` hides. Exposed are the meanings that state them: `gsem` at both types, and
`Valuation.ofRoots`. `Sem.isValue` and `Sem.decodeWith` are hidden and have their equations. This file is itself a client
of `KicsLean.Lifted` and `KicsLean.Meaning` that uses both by their laws alone.
-/

public section

namespace KicsLean

/-! ## Results that are values -/

namespace Sem

/-- The result is a value. -/
def isValue {β : Type} : Sem β → Bool
  | value _ => Bool.true
  | _ => Bool.false

@[simp] theorem isValue_value {β : Type} (v : β) : (value v).isValue = Bool.true := by rfl
@[simp] theorem isValue_fail {β : Type} : (fail : Sem β).isValue = Bool.false := by rfl
@[simp] theorem isValue_cut {β : Type} : (cut : Sem β).isValue = Bool.false := by rfl

attribute [simp] map_value map_fail map_cut

/-- Decode a ground result. -/
def decodeWith {β : Type} (dec : GTerm → Option β) : Sem GTerm → Sem β
  | value g => ofOption (dec g)
  | fail => fail
  | cut => cut

theorem decodeWith_value {β : Type} (dec : GTerm → Option β) (g : GTerm) :
    (value g).decodeWith dec = ofOption (dec g) := by rfl
theorem decodeWith_fail {β : Type} (dec : GTerm → Option β) : fail.decodeWith dec = fail := by rfl
theorem decodeWith_cut {β : Type} (dec : GTerm → Option β) : cut.decodeWith dec = cut := by rfl

theorem decodeWith_eq_value_iff {β : Type} {dec : GTerm → Option β} {s : Sem GTerm} {v : β} :
    s.decodeWith dec = value v ↔ ∃ g, s = value g ∧ dec g = some v := by
  cases s with
  | value g =>
    rw [decodeWith_value, ofOption_eq_value_iff]
    exact ⟨fun h => ⟨g, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | fail => rw [decodeWith_fail]; exact ⟨fun h => (nomatch h), fun ⟨_, e, _⟩ => (nomatch e)⟩
  | cut => rw [decodeWith_cut]; exact ⟨fun h => (nomatch h), fun ⟨_, e, _⟩ => (nomatch e)⟩

end Sem

theorem sat_nil (σ : Valuation) : σ ⊨ ([] : Binds) := fun _ h => nomatch h

theorem sat_cons (σ : Valuation) (b : ID × Decision) (bs : Binds) :
    (σ ⊨ (b :: bs)) ↔ b.2.holds σ b.1 = true ∧ (σ ⊨ bs) := by
  simp [Sat]

theorem sat_append (σ : Valuation) (bs cs : Binds) :
    (σ ⊨ (bs ++ cs)) ↔ (σ ⊨ bs) ∧ (σ ⊨ cs) := by
  simp only [Sat, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h₁, h₂⟩ e (he | he)
    · exact h₁ e he
    · exact h₂ e he

theorem sat_reverse (σ : Valuation) (bs : Binds) : (σ ⊨ bs.reverse) ↔ (σ ⊨ bs) := by
  simp [Sat]

theorem holds_ctor_zero (σ : Valuation) (i : ID) (k : Nat) :
    (Decision.ctor k 0).holds σ i = true ↔ σ i = .app k [] := by
  simp only [Decision.holds_ctor_iff, List.length_eq_zero_iff]
  constructor
  · rintro ⟨_, h, rfl⟩; exact h
  · intro h; exact ⟨[], h, rfl⟩

theorem holds_alias (σ : Valuation) (i j : ID) :
    (Decision.alias j).holds σ i = true ↔ σ i = σ j := Decision.holds_alias_iff

/-- Coherence for a unary constructor: `σ i = app k [y]` exactly when `σ i` has
constructor `k` with one argument and `σ (child 0 i) = y`. -/
theorem holds_ctor_one (σ : Valuation) (hσ : Coherent σ) (i : ID) (k : Nat) (y : GTerm) :
    ((Decision.ctor k 1).holds σ i = true ∧ σ (i.child 0) = y) ↔ σ i = .app k [y] := by
  simp only [Decision.holds_ctor_iff]
  constructor
  · rintro ⟨⟨as, hi, hlen⟩, hy⟩
    match as, hlen with
    | [a], _ =>
      have h := hσ i 0 (by rw [hi]; simp)
      simp only [hi, GTerm.args_app] at h
      rw [hi, ← hy, ID.child_eq, ← h]
      rfl
  · intro hi
    refine ⟨⟨[y], hi, rfl⟩, ?_⟩
    have h := hσ i 0 (by rw [hi]; simp)
    simp only [hi, GTerm.args_app] at h
    rw [ID.child_eq, ← h]
    rfl

/-! ## The outcome of a unifier call -/

/-- What a unifier call `r` with operand meanings `ga`, `gb`, accumulated bindings `bs` and
continuation meaning `cont` may do under `σ`:

* both operands are values `x`, `y`: it fails with `x ≠ y`, or continues with new bindings
  `new` that `σ` satisfies exactly when `x = y`;
* otherwise it fails, or it is cut and one operand is cut. -/
structure UnifyOutcome (σ : Valuation) (ga gb : Sem GTerm) (r : Sem Bool) (bs : Binds)
    (cont : Binds → Sem Bool) : Prop where
  values : ∀ x y, ga = .value x → gb = .value y →
    (x ≠ y ∧ r = .fail) ∨ ∃ new : Binds, ((σ ⊨ new) ↔ x = y) ∧ r = cont (new ++ bs)
  noValue : (ga.isValue && gb.isValue) = Bool.false →
    r = .fail ∨ (r = .cut ∧ (ga = .cut ∨ gb = .cut))

namespace UnifyOutcome

variable {σ : Valuation} {ga gb : Sem GTerm} {r : Sem Bool} {bs : Binds}
  {cont : Binds → Sem Bool}

theorem symm (h : UnifyOutcome σ ga gb r bs cont) : UnifyOutcome σ gb ga r bs cont where
  values x y hx hy := by
    rcases h.values y x hy hx with ⟨hne, hr⟩ | ⟨new, hiff, hr⟩
    · exact Or.inl ⟨fun e => hne e.symm, hr⟩
    · exact Or.inr ⟨new, hiff.trans eq_comm, hr⟩
  noValue hn := by
    rcases h.noValue (by rw [Bool.and_comm]; exact hn) with hr | ⟨hr, hc⟩
    · exact Or.inl hr
    · exact Or.inr ⟨hr, hc.symm⟩

/-- A failing call with an operand that fails. -/
theorem of_fail_left (hr : r = .fail) (ha : ga = .fail) : UnifyOutcome σ ga gb r bs cont where
  values x _ hx _ := by rw [ha] at hx; cases hx
  noValue _ := Or.inl hr

theorem of_fail_right (hr : r = .fail) (hb : gb = .fail) : UnifyOutcome σ ga gb r bs cont :=
  (of_fail_left hr hb).symm

theorem of_cut_left (hr : r = .cut) (ha : ga = .cut) : UnifyOutcome σ ga gb r bs cont where
  values x _ hx _ := by rw [ha] at hx; cases hx
  noValue _ := Or.inr ⟨hr, Or.inl ha⟩

theorem of_cut_right (hr : r = .cut) (hb : gb = .cut) : UnifyOutcome σ ga gb r bs cont :=
  (of_cut_left hr hb).symm

/-- A call that fails at once on operands with different shapes. -/
theorem of_clash (hr : r = .fail) (hne : ∀ x y, ga = .value x → gb = .value y → x ≠ y) :
    UnifyOutcome σ ga gb r bs cont where
  values x y hx hy := Or.inl ⟨hne x y hx hy, hr⟩
  noValue _ := Or.inl hr

/-- A call that continues with `new` on value operands. -/
theorem of_cont (x y : GTerm) (ha : ga = .value x) (hb : gb = .value y) (new : Binds)
    (hiff : (σ ⊨ new) ↔ x = y) (hr : r = cont (new ++ bs)) : UnifyOutcome σ ga gb r bs cont where
  values x' y' hx hy := by
    rw [ha] at hx; rw [hb] at hy; cases hx; cases hy
    exact Or.inr ⟨new, hiff, hr⟩
  noValue hn := by rw [ha, hb] at hn; cases hn

/-- Both operand meanings under a unary constructor `k`. -/
theorem map_app (k : Nat) {bs' : Binds} {cont' : Binds → Sem Bool}
    (h : UnifyOutcome σ ga gb r bs' cont') (hcont : ∀ new, cont' (new ++ bs') = cont (new ++ bs)) :
    UnifyOutcome σ (ga.map fun g => .app k [g]) (gb.map fun g => .app k [g]) r bs cont where
  values x y hx hy := by
    obtain ⟨x', ha, rfl⟩ := Sem.map_eq_value_iff.mp hx
    obtain ⟨y', hb, rfl⟩ := Sem.map_eq_value_iff.mp hy
    rcases h.values x' y' ha hb with ⟨hne, hr⟩ | ⟨new, hiff, hr⟩
    · exact Or.inl ⟨fun e => hne (by cases e; rfl), hr⟩
    · refine Or.inr ⟨new, ?_, hr.trans (hcont new)⟩
      rw [hiff]
      constructor
      · intro e; rw [e]
      · intro e; cases e; rfl
  noValue hn := by
    have hn' : (ga.isValue && gb.isValue) = Bool.false := by
      cases ga <;> cases gb <;> simp_all
    rcases h.noValue hn' with hr | ⟨hr, hc⟩
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases hc with hc | hc
      · exact Or.inl (by rw [hc, Sem.map_cut])
      · exact Or.inr (by rw [hc, Sem.map_cut])

end UnifyOutcome

/-! ## Peano numbers -/

namespace N.L

/-- The untyped meaning of a term under `σ`: a ground term, not decoded. -/
@[expose] def gsem (σ : Valuation) : N.L → Sem GTerm
  | .zero => .value (.app 0 [])
  | .succ x => (gsem σ x).map fun g => .app 1 [g]
  | .choice i ars alts => match choose σ i ars with
    | some k => gsem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .value (σ i)
  | .guard _ c x => c.gate σ (gsem σ x)
  | .cut => .cut

/-- `sem` is `gsem` followed by decoding. -/
theorem sem_eq_gsem (σ : Valuation) : ∀ t : N.L, sem σ t = (gsem σ t).decodeWith decode
  | .zero => (Sem.ofOption_some 0).symm
  | .succ x => by
    simp only [sem, gsem, sem_eq_gsem σ x]
    cases gsem σ x <;>
      simp only [Sem.decodeWith_value, Sem.decodeWith_fail, Sem.decodeWith_cut, Sem.map_value, Sem.map_fail, Sem.map_cut]
    rename_i g
    simp only [decode]
    cases decode g <;> simp [Sem.ofOption_some, Sem.ofOption_none]
  | .choice i ars alts => by
    simp only [sem, gsem]
    cases choose σ i ars with
    | some k => exact sem_eq_gsem σ (alts k)
    | none => exact (Sem.decodeWith_fail _).symm
  | .fail => (Sem.decodeWith_fail _).symm
  | .hole _ => (Sem.decodeWith_value ..).symm
  | .guard _ c x => by
    cases c with
    | bind bs₀ =>
      simp only [sem, gsem, Constraint.gate_bind]
      split
      · exact sem_eq_gsem σ x
      · exact (Sem.decodeWith_fail _).symm
    | atom _ => simp only [sem, gsem, Constraint.gate_atom, Sem.decodeWith_cut]
  | .cut => (Sem.decodeWith_cut _).symm

/-- Decoding is injective. -/
theorem decode_inj : ∀ {g g' : GTerm} {v : Nat}, decode g = some v → decode g' = some v → g = g'
  | .app 0 [], .app 0 [], _, _, _ => rfl
  | .app 0 [], .app 1 [_], _, h, h' => by
    simp only [decode] at h h'; cases h
    simp only [Option.map_eq_some_iff] at h'; obtain ⟨_, _, h'⟩ := h'; cases h'
  | .app 1 [_], .app 0 [], _, h, h' => by
    simp only [decode] at h h'; cases h'
    simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h
  | .app 1 [g], .app 1 [g'], _, h, h' => by
    simp only [decode, Option.map_eq_some_iff] at h h'
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨b, hb, hab⟩ := h'
    have : b = a := by omega
    subst this
    rw [decode_inj ha hb]
  | .app 0 (_ :: _), _, _, h, _ => by simp [decode] at h
  | .app 1 [], _, _, h, _ => by simp [decode] at h
  | .app 1 (_ :: _ :: _), _, _, h, _ => by simp [decode] at h
  | .app (_ + 2) _, _, _, h, _ => by simp [decode] at h
  | .app 0 [], .app 0 (_ :: _), _, _, h' => by simp [decode] at h'
  | .app 0 [], .app 1 [], _, _, h' => by simp [decode] at h'
  | .app 0 [], .app 1 (_ :: _ :: _), _, _, h' => by simp [decode] at h'
  | .app 0 [], .app (_ + 2) _, _, _, h' => by simp [decode] at h'
  | .app 1 [_], .app 0 (_ :: _), _, _, h' => by simp [decode] at h'
  | .app 1 [_], .app 1 [], _, _, h' => by simp [decode] at h'
  | .app 1 [_], .app 1 (_ :: _ :: _), _, _, h' => by simp [decode] at h'
  | .app 1 [_], .app (_ + 2) _, _, _, h' => by simp [decode] at h'

variable {σ : Valuation}

/-- The outcome of a call whose result is a `choice` over the alternatives of an operand. -/
theorem outcome_choice_right {ga : Sem GTerm} {i : ID} {ars : List Nat} {alts : N.L → N.L}
    {bs : Binds} {cont : Binds → Sem Bool} (f : N.L → Bool.L) (alts' : Nat → N.L)
    (ih : ∀ q, UnifyOutcome σ ga (gsem σ (alts' q)) (Bool.L.sem σ (f (alts' q))) bs cont) :
    UnifyOutcome σ ga (gsem σ (.choice i ars alts'))
      (Bool.L.sem σ (.choice i ars fun q => f (alts' q))) bs cont := by
  have _ := alts
  simp only [gsem, Bool.L.sem]
  cases choose σ i ars with
  | some q => exact ih q
  | none => exact .of_fail_right rfl rfl

/-- The four cases that every unifier function shares. For an `f` that lets lifting's constructors through (`Passes`),
the outcome for a `choice`, `guard`, `fail` or `cut` follows from the outcomes for the operands below it. -/
private theorem passes_choice {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : N.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) {i : ID} {ars : List Nat} {alts : Nat → N.L}
    (ih : ∀ q, UnifyOutcome σ ga (gsem σ (alts q)) (Bool.L.sem σ (f (alts q))) bs cont) :
    UnifyOutcome σ ga (gsem σ (.choice i ars alts)) (Bool.L.sem σ (f (.choice i ars alts))) bs cont :=
  (congrArg (Bool.L.sem σ) (hf.choice i ars alts)) ▸ outcome_choice_right (alts := id) f alts ih

private theorem passes_guard {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : N.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) {g : ID} {c : Constraint} {x : N.L}
    (ih : UnifyOutcome σ ga (gsem σ x) (Bool.L.sem σ (f x)) bs cont) :
    UnifyOutcome σ ga (gsem σ (.guard g c x)) (Bool.L.sem σ (f (.guard g c x))) bs cont := by
  rw [show f (.guard g c x) = .guard g c (f x) from hf.guard g c x]
  cases c with
  | bind bs₀ =>
    simp only [gsem, Bool.L.sem, Constraint.gate_bind]
    split
    · exact ih
    · exact .of_fail_right rfl rfl
  | atom _ => exact .of_cut_right (Constraint.gate_atom ..) (Constraint.gate_atom ..)

private theorem passes_fail {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : N.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) :
    UnifyOutcome σ ga (gsem σ N.L.fail) (Bool.L.sem σ (f .fail)) bs cont :=
  .of_fail_right (congrArg (Bool.L.sem σ) hf.fail) rfl

private theorem passes_cut {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : N.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) :
    UnifyOutcome σ ga (gsem σ N.L.cut) (Bool.L.sem σ (f .cut)) bs cont :=
  .of_cut_right (congrArg (Bool.L.sem σ) hf.cut) rfl

/-- `bindK i b`: the hole `i` against `b`. -/
theorem bindK_outcome (hσ : Coherent σ) :
    ∀ (b : N.L) (i : ID) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (.value (σ i)) (gsem σ b) (Bool.L.sem σ (bindK i b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .zero, i, bs, k =>
    .of_cont _ _ rfl rfl [(i, .ctor 0 0)]
      (by rw [sat_cons, holds_ctor_zero]; simp [sat_nil]) (congrArg (Bool.L.sem σ) (bindK_zero ..))
  | .succ b, i, bs, k => by
    have ih := bindK_outcome hσ b (i.child 0) ((i, .ctor 1 1) :: bs) k
    refine ⟨fun x y hx hy => ?_, fun hn => ?_⟩
    · cases hx
      cases hb : gsem σ b with
      | value y' =>
        have hy' : y = .app 1 [y'] := by simp only [gsem, hb, Sem.map_value] at hy; cases hy; rfl
        subst hy'
        rcases ih.values _ y' rfl hb with ⟨hne, hr⟩ | ⟨new, hiff, hr⟩
        · refine Or.inl ⟨fun e => hne ?_, (congrArg (Bool.L.sem σ) (bindK_succ ..)).trans hr⟩
          exact ((holds_ctor_one σ hσ i 1 y').mpr e).2
        · refine Or.inr ⟨new ++ [(i, .ctor 1 1)], ?_, by simpa [bindK_succ] using hr⟩
          rw [sat_append, sat_cons, hiff, ← holds_ctor_one σ hσ i 1 y']
          simp only [sat_nil, and_true]
          exact And.comm
      | fail => rw [gsem, hb, Sem.map_fail] at hy; cases hy
      | cut => rw [gsem, hb, Sem.map_cut] at hy; cases hy
    · have hn' : ((Sem.value (σ (i.child 0))).isValue && (gsem σ b).isValue) = Bool.false := by
        simp only [gsem] at hn; cases h : gsem σ b <;> simp_all
      rcases ih.noValue hn' with hr | ⟨hr, hc⟩
      · exact Or.inl ((congrArg (Bool.L.sem σ) (bindK_succ ..)).trans hr)
      · refine Or.inr ⟨(congrArg (Bool.L.sem σ) (bindK_succ ..)).trans hr, Or.inr ?_⟩
        rcases hc with hc | hc
        · cases hc
        · simp only [gsem, hc, Sem.map_cut]
  | .hole j, i, bs, k => by
    by_cases h : i = j
    · subst h
      exact .of_cont _ _ rfl rfl [] (by simp [sat_nil]) (by
        rw [show bindK i (.hole i) bs k = _ from (bindK_passes bs k i).hole i, ite_eq_left rfl]; rfl)
    · exact .of_cont _ _ rfl rfl [(i, .alias j)]
        (by rw [sat_cons, holds_alias]; simp [sat_nil]) (by
          rw [show bindK i (.hole j) bs k = _ from (bindK_passes bs k i).hole j, ite_eq_right h]; rfl)
  | .choice _ _ alts, i, bs, k =>
    passes_choice (bindK_passes bs k i) fun q => bindK_outcome hσ (alts q) i bs k
  | .guard _ _ x, i, bs, k =>
    passes_guard (bindK_passes bs k i) (bindK_outcome hσ x i bs k)
  | .fail, i, bs, k =>
    passes_fail (bindK_passes bs k i)
  | .cut, i, bs, k =>
    passes_cut (bindK_passes bs k i)

/-- `unifyZero b`: `zero` against `b`. -/
theorem unifyZero_outcome :
    ∀ (b : N.L) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (.value (.app 0 [])) (gsem σ b) (Bool.L.sem σ (unifyZero b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .zero, bs, k => .of_cont _ _ rfl rfl [] (by simp [sat_nil]) (congrArg (Bool.L.sem σ) (unifyZero_zero ..))
  | .succ b, _, _ => .of_clash (congrArg (Bool.L.sem σ) (unifyZero_succ ..)) fun x y hx hy => by
      cases hx; obtain ⟨_, _, rfl⟩ := Sem.map_eq_value_iff.mp hy
      intro e; cases e
  | .hole j, bs, k =>
    .of_cont _ _ rfl rfl [(j, .ctor 0 0)]
      (by rw [sat_cons, holds_ctor_zero]; simp [sat_nil, eq_comm])
      (congrArg (Bool.L.sem σ) ((unifyZero_passes bs k).hole j))
  | .choice _ _ alts, bs, k =>
    passes_choice (unifyZero_passes bs k) fun q => unifyZero_outcome (alts q) bs k
  | .guard _ _ x, bs, k =>
    passes_guard (unifyZero_passes bs k) (unifyZero_outcome x bs k)
  | .fail, bs, k =>
    passes_fail (unifyZero_passes bs k)
  | .cut, bs, k =>
    passes_cut (unifyZero_passes bs k)

/-- `unifySucc rec a b`: `succ a` against `b`, given the outcome of `rec` on `a`. -/
theorem unifySucc_outcome (hσ : Coherent σ) (rec : N.L → Binds → UnifyK → Bool.L) (a : N.L)
    (hrec : ∀ (b : N.L) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (gsem σ a) (gsem σ b) (Bool.L.sem σ (rec b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))) :
    ∀ (b : N.L) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (gsem σ (.succ a)) (gsem σ b) (Bool.L.sem σ (unifySucc rec a b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .zero, _, _ => .of_clash (congrArg (Bool.L.sem σ) (unifySucc_zero ..)) fun x y hx hy => by
      cases hy; obtain ⟨_, _, rfl⟩ := Sem.map_eq_value_iff.mp hx
      intro e; cases e
  | .succ b, bs, k => by
    rw [unifySucc_succ]; exact (hrec b bs k).map_app 1 fun _ => rfl
  | .hole j, bs, k => by
    rw [show unifySucc rec a (.hole j) bs k = _ from (unifySucc_passes bs k rec a).hole j]
    exact (bindK_outcome hσ (.succ a) j bs k).symm
  | .choice _ _ alts, bs, k =>
    passes_choice (unifySucc_passes bs k rec a) fun q => unifySucc_outcome hσ rec a hrec (alts q) bs k
  | .guard _ _ x, bs, k =>
    passes_guard (unifySucc_passes bs k rec a) (unifySucc_outcome hσ rec a hrec x bs k)
  | .fail, bs, k =>
    passes_fail (unifySucc_passes bs k rec a)
  | .cut, bs, k =>
    passes_cut (unifySucc_passes bs k rec a)

/-- `unifyK a b`: the main lemma, by structural induction on `a`. -/
theorem unifyK_outcome (hσ : Coherent σ) :
    ∀ (a b : N.L) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (gsem σ a) (gsem σ b) (Bool.L.sem σ (unifyK a b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .zero, b, bs, k => unifyK_zero bs k b ▸ unifyZero_outcome b bs k
  | .succ a, b, bs, k => by
    rw [unifyK_succ]; exact unifySucc_outcome hσ (unifyK a) a (unifyK_outcome hσ a) b bs k
  | .hole i, b, bs, k => by
    rw [show unifyK (.hole i) b bs k = _ from (unifyK_passes bs k b).hole i]; exact bindK_outcome hσ b i bs k
  | .choice _ _ alts, b, bs, k =>
    (passes_choice (unifyK_passes bs k b) fun q => (unifyK_outcome hσ (alts q) b bs k).symm).symm
  | .guard _ _ a, b, bs, k =>
    (passes_guard (unifyK_passes bs k b) (unifyK_outcome hσ a b bs k).symm).symm
  | .fail, b, bs, k =>
    (passes_fail (unifyK_passes bs k b)).symm
  | .cut, b, bs, k =>
    (passes_cut (unifyK_passes bs k b)).symm

end N.L

/-! ## The top-level continuation -/

/-- The meaning of `unify.done g bs`: `true` when `σ` satisfies the bindings, else failure. -/
theorem unify_done_sem (σ : Valuation) (g : ID) (bs : Binds) :
    Bool.L.sem σ (unify.done g bs) = if satB σ bs then .value Bool.true else .fail := by
  cases bs with
  | nil => rw [ite_eq_left ((satB_iff σ []).mpr (sat_nil σ)), unify.done_nil]; rfl
  | cons b bs =>
    have hiff : (Constraint.bind (b :: bs).reverse).holds σ = true ↔ satB σ (b :: bs) = true :=
      Constraint.holds_bind_iff.trans ((sat_reverse σ _).trans (satB_iff σ _).symm)
    simp only [unify.done_cons, Bool.L.sem, Constraint.gate_bind]
    by_cases h : satB σ (b :: bs) = true
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mp h')]

/-- Consequences of an outcome for the top-level call. -/
theorem outcome_top {σ : Valuation} {ga gb : Sem GTerm} {r : Sem Bool} (g : ID)
    (h : UnifyOutcome σ ga gb r [] fun bs' => Bool.L.sem σ (unify.done g bs')) :
    (∀ x y, ga = .value x → gb = .value y → r = if x = y then .value Bool.true else .fail) ∧
    ((ga.isValue && gb.isValue) = Bool.false → r = .fail ∨ (r = .cut ∧ (ga = .cut ∨ gb = .cut))) := by
  refine ⟨fun x y hx hy => ?_, h.noValue⟩
  rcases h.values x y hx hy with ⟨hne, hr⟩ | ⟨new, hiff, hr⟩
  · simp [hr, hne]
  · rw [hr, List.append_nil, unify_done_sem]
    by_cases hxy : x = y
    · rw [ite_eq_left ((satB_iff σ new).mpr (hiff.mpr hxy)), ite_eq_left hxy]
    · rw [ite_eq_right hxy, ite_eq_right]
      intro hs; exact hxy (hiff.mp ((satB_iff σ new).mp hs))

/-- From the outcome facts: the result is `true` exactly when both operands mean the same
ground term. -/
theorem top_true_iff {ga gb : Sem GTerm} {r : Sem Bool}
    (hv : ∀ x y, ga = .value x → gb = .value y → r = if x = y then .value Bool.true else .fail)
    (hn : (ga.isValue && gb.isValue) = Bool.false → r = .fail ∨ (r = .cut ∧ (ga = .cut ∨ gb = .cut))) :
    r = .value Bool.true ↔ ∃ x, ga = .value x ∧ gb = .value x := by
  constructor
  · intro hr
    cases ha : ga with
    | value x =>
      cases hb : gb with
      | value y =>
        have := hv x y ha hb
        by_cases hxy : x = y
        · exact ⟨x, rfl, by rw [hxy]⟩
        · rw [ite_eq_right hxy, hr] at this; cases this
      | fail => rcases hn (by simp [ha, hb]) with h | ⟨h, _⟩ <;> rw [hr] at h <;> cases h
      | cut => rcases hn (by simp [ha, hb]) with h | ⟨h, _⟩ <;> rw [hr] at h <;> cases h
    | fail => rcases hn (by simp [ha]) with h | ⟨h, _⟩ <;> rw [hr] at h <;> cases h
    | cut => rcases hn (by simp [ha]) with h | ⟨h, _⟩ <;> rw [hr] at h <;> cases h
  · rintro ⟨x, ha, hb⟩
    simpa using hv x x ha hb

theorem top_ne_false {ga gb : Sem GTerm} {r : Sem Bool}
    (hv : ∀ x y, ga = .value x → gb = .value y → r = if x = y then .value Bool.true else .fail)
    (hn : (ga.isValue && gb.isValue) = Bool.false → r = .fail ∨ (r = .cut ∧ (ga = .cut ∨ gb = .cut))) :
    r ≠ .value Bool.false := by
  intro hr
  cases ha : ga <;> cases hb : gb
  case value.value x y =>
    have := hv x y ha hb
    rw [hr] at this; split at this <;> cases this
  all_goals (rcases hn (by simp [ha, hb]) with h | ⟨h, _⟩ <;> rw [hr] at h <;> cases h)

theorem top_cut {ga gb : Sem GTerm} {r : Sem Bool}
    (hv : ∀ x y, ga = .value x → gb = .value y → r = if x = y then .value Bool.true else .fail)
    (hn : (ga.isValue && gb.isValue) = Bool.false → r = .fail ∨ (r = .cut ∧ (ga = .cut ∨ gb = .cut))) :
    r = .cut → ga = .cut ∨ gb = .cut := by
  intro hr
  cases ha : ga <;> cases hb : gb
  case value.value x y =>
    have := hv x y ha hb
    rw [hr] at this; split at this <;> cases this
  all_goals (rcases hn (by simp [ha, hb]) with h | ⟨_, h⟩
             · rw [hr] at h; cases h
             · rw [ha, hb] at h; exact h)

/-! ## `=:=` on Peano numbers -/

namespace N.L

variable {σ : Valuation}

/-- What `unifyK_outcome` says of the call `unify s a b`. -/
private theorem unify_outcome (hσ : Coherent σ) (s : Supply) (a b : N.L) :
    (∀ x y, gsem σ a = .value x → gsem σ b = .value y →
      Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail) ∧
    (((gsem σ a).isValue && (gsem σ b).isValue) = Bool.false →
      Bool.L.sem σ (unify s a b) = .fail ∨
      (Bool.L.sem σ (unify s a b) = .cut ∧ (gsem σ a = .cut ∨ gsem σ b = .cut))) :=
  unify_eq s a b ▸ outcome_top s.id (unifyK_outcome hσ a b [] (unify.done s.id))

/-- **Operand equality (untyped).** If both operands mean ground terms, `a =:= b` means
`true` when they are equal and fails otherwise. -/
theorem unify_values (hσ : Coherent σ) (s : Supply) (a b : N.L) {x y : GTerm}
    (ha : gsem σ a = .value x) (hb : gsem σ b = .value y) :
    Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail :=
  (unify_outcome hσ s a b).1 x y ha hb

/-- `a =:= b` means `true` exactly when both operands mean the same ground term. -/
theorem unify_true_iff (hσ : Coherent σ) (s : Supply) (a b : N.L) :
    Bool.L.sem σ (unify s a b) = .value Bool.true ↔ ∃ x, gsem σ a = .value x ∧ gsem σ b = .value x :=
  let h := unify_outcome hσ s a b
  top_true_iff h.1 h.2

/-- `a =:= b` never means `false`: a mismatch fails. -/
theorem unify_ne_false (hσ : Coherent σ) (s : Supply) (a b : N.L) :
    Bool.L.sem σ (unify s a b) ≠ .value Bool.false :=
  let h := unify_outcome hσ s a b
  top_ne_false h.1 h.2

/-- A cut result comes from a cut operand: `=:=` needs no fuel of its own (B8). -/
theorem unify_cut (hσ : Coherent σ) (s : Supply) (a b : N.L) :
    Bool.L.sem σ (unify s a b) = .cut → gsem σ a = .cut ∨ gsem σ b = .cut :=
  let h := unify_outcome hσ s a b
  top_cut h.1 h.2

/-- **Operand equality (typed), REVIEW-3Y-2D-T2 §4.2.** If both operands evaluate to
numbers, `a =:= b` means `true` exactly when the numbers are equal, and fails otherwise. -/
theorem unify_sem (hσ : Coherent σ) (s : Supply) (a b : N.L) {x y : Nat}
    (ha : sem σ a = .value x) (hb : sem σ b = .value y) :
    Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail := by
  rw [sem_eq_gsem] at ha hb
  obtain ⟨ga, hga, hda⟩ := Sem.decodeWith_eq_value_iff.mp ha
  obtain ⟨gb, hgb, hdb⟩ := Sem.decodeWith_eq_value_iff.mp hb
  rw [unify_values hσ s a b hga hgb]
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left (decode_inj hda hdb), ite_eq_left rfl]
  · rw [ite_eq_right hxy, ite_eq_right]
    intro e; subst e; rw [hda] at hdb; cases hdb; exact hxy rfl

/-- The review's warning (§4.2): with an ill-typed valuation, `hole i =:= hole i` succeeds
although `hole i` decodes to no number. The typed theorem needs its value premises. -/
theorem selfUnify_illTyped (s : Supply) (i : ID) :
    let σ : Valuation := fun _ => .app 1 []
    Coherent σ ∧ Bool.L.sem σ (unify s (hole i) (hole i)) = .value Bool.true ∧
      sem σ (hole i) = .fail := by
  refine ⟨fun _ t h => absurd h (by simp [GTerm.arity]), ?_, Sem.ofOption_none⟩
  rw [unify_eq, show Unify.unifyK (hole i) (hole i) [] (unify.done s.id) = _ from (unifyK_passes [] _ (hole i)).hole i,
    show bindK i (hole i) [] (unify.done s.id) = _ from (bindK_passes [] _ i).hole i, ite_eq_left rfl, unify.done_nil]
  rfl

end N.L

/-! ## Booleans -/

namespace Bool.L

/-- The untyped meaning of a term under `σ`. -/
@[expose] def gsem (σ : Valuation) : Bool.L → Sem GTerm
  | .false => .value (.app 0 [])
  | .true => .value (.app 1 [])
  | .choice i ars alts => match choose σ i ars with
    | some k => gsem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .value (σ i)
  | .guard _ c x => c.gate σ (gsem σ x)
  | .cut => .cut

/-- `sem` is `gsem` followed by decoding. -/
theorem sem_eq_gsem (σ : Valuation) : ∀ t : Bool.L, sem σ t = (gsem σ t).decodeWith decode
  | .false => (Sem.ofOption_some Bool.false).symm
  | .true => (Sem.ofOption_some Bool.true).symm
  | .choice i ars alts => by
    simp only [sem, gsem]
    cases choose σ i ars with
    | some k => exact sem_eq_gsem σ (alts k)
    | none => exact (Sem.decodeWith_fail _).symm
  | .fail => (Sem.decodeWith_fail _).symm
  | .hole _ => (Sem.decodeWith_value ..).symm
  | .guard _ c x => by
    cases c with
    | bind bs₀ =>
      simp only [sem, gsem, Constraint.gate_bind]
      split
      · exact sem_eq_gsem σ x
      · exact (Sem.decodeWith_fail _).symm
    | atom _ =>
      exact (Constraint.gate_atom ..).trans
        ((congrArg (Sem.decodeWith decode) (Constraint.gate_atom ..)).trans (Sem.decodeWith_cut _)).symm
  | .cut => (Sem.decodeWith_cut _).symm

/-- Decoding is injective. -/
theorem decode_inj {g g' : GTerm} {v : Bool} (h : decode g = some v) (h' : decode g' = some v) :
    g = g' := by
  match g, g', h, h' with
  | .app 0 [], .app 0 [], _, _ => rfl
  | .app 1 [], .app 1 [], _, _ => rfl
  | .app 0 [], .app 1 [], h, h' => simp [decode] at h h'; rw [h] at h'; cases h'
  | .app 1 [], .app 0 [], h, h' => simp [decode] at h h'; rw [h] at h'; cases h'
  | .app 0 (_ :: _), _, h, _ => simp [decode] at h
  | .app 1 (_ :: _), _, h, _ => simp [decode] at h
  | .app (_ + 2) _, _, h, _ => simp [decode] at h
  | .app 0 [], .app 0 (_ :: _), _, h' => simp [decode] at h'
  | .app 0 [], .app 1 (_ :: _), _, h' => simp [decode] at h'
  | .app 0 [], .app (_ + 2) _, _, h' => simp [decode] at h'
  | .app 1 [], .app 0 (_ :: _), _, h' => simp [decode] at h'
  | .app 1 [], .app 1 (_ :: _), _, h' => simp [decode] at h'
  | .app 1 [], .app (_ + 2) _, _, h' => simp [decode] at h'

variable {σ : Valuation}

theorem outcome_choice_right {ga : Sem GTerm} {i : ID} {ars : List Nat}
    {bs : Binds} {cont : Binds → Sem Bool} (f : Bool.L → Bool.L) (alts' : Nat → Bool.L)
    (ih : ∀ q, UnifyOutcome σ ga (gsem σ (alts' q)) (Bool.L.sem σ (f (alts' q))) bs cont) :
    UnifyOutcome σ ga (gsem σ (.choice i ars alts'))
      (Bool.L.sem σ (.choice i ars fun q => f (alts' q))) bs cont := by
  simp only [gsem, Bool.L.sem]
  cases choose σ i ars with
  | some q => exact ih q
  | none => exact .of_fail_right rfl rfl

/-- The four cases that every unifier function shares. For an `f` that lets lifting's constructors through (`Passes`),
the outcome for a `choice`, `guard`, `fail` or `cut` follows from the outcomes for the operands below it. -/
private theorem passes_choice {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : Bool.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) {i : ID} {ars : List Nat} {alts : Nat → Bool.L}
    (ih : ∀ q, UnifyOutcome σ ga (gsem σ (alts q)) (Bool.L.sem σ (f (alts q))) bs cont) :
    UnifyOutcome σ ga (gsem σ (.choice i ars alts)) (Bool.L.sem σ (f (.choice i ars alts))) bs cont :=
  (congrArg (Bool.L.sem σ) (hf.choice i ars alts)) ▸ outcome_choice_right f alts ih

private theorem passes_guard {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : Bool.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) {g : ID} {c : Constraint} {x : Bool.L}
    (ih : UnifyOutcome σ ga (gsem σ x) (Bool.L.sem σ (f x)) bs cont) :
    UnifyOutcome σ ga (gsem σ (.guard g c x)) (Bool.L.sem σ (f (.guard g c x))) bs cont := by
  rw [show f (.guard g c x) = .guard g c (f x) from hf.guard g c x]
  cases c with
  | bind bs₀ =>
    simp only [gsem, Bool.L.sem, Constraint.gate_bind]
    split
    · exact ih
    · exact .of_fail_right rfl rfl
  | atom _ => exact .of_cut_right (Constraint.gate_atom ..) (Constraint.gate_atom ..)

private theorem passes_fail {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : Bool.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) :
    UnifyOutcome σ ga (gsem σ Bool.L.fail) (Bool.L.sem σ (f .fail)) bs cont :=
  .of_fail_right (congrArg (Bool.L.sem σ) hf.fail) rfl

private theorem passes_cut {ga : Sem GTerm} {bs : Binds} {cont : Binds → Sem Bool} {f : Bool.L → Bool.L}
    {h : ID → Bool.L} (hf : Passes f h) :
    UnifyOutcome σ ga (gsem σ Bool.L.cut) (Bool.L.sem σ (f .cut)) bs cont :=
  .of_cut_right (congrArg (Bool.L.sem σ) hf.cut) rfl

/-- `bindK i b`: the hole `i` against `b`. -/
theorem bindK_outcome :
    ∀ (b : Bool.L) (i : ID) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (.value (σ i)) (gsem σ b) (Bool.L.sem σ (bindK i b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .false, i, bs, k =>
    .of_cont _ _ rfl rfl [(i, .ctor 0 0)]
      (by rw [sat_cons, holds_ctor_zero]; simp [sat_nil]) (congrArg (Bool.L.sem σ) (bindK_false ..))
  | .true, i, bs, k =>
    .of_cont _ _ rfl rfl [(i, .ctor 1 0)]
      (by rw [sat_cons, holds_ctor_zero]; simp [sat_nil]) (congrArg (Bool.L.sem σ) (bindK_true ..))
  | .hole j, i, bs, k => by
    by_cases h : i = j
    · subst h
      exact .of_cont _ _ rfl rfl [] (by simp [sat_nil]) (by
        rw [show bindK i (.hole i) bs k = _ from (bindK_passes bs k i).hole i, ite_eq_left rfl]; rfl)
    · exact .of_cont _ _ rfl rfl [(i, .alias j)]
        (by rw [sat_cons, holds_alias]; simp [sat_nil]) (by
          rw [show bindK i (.hole j) bs k = _ from (bindK_passes bs k i).hole j, ite_eq_right h]; rfl)
  | .choice _ _ alts, i, bs, k =>
    passes_choice (bindK_passes bs k i) fun q => bindK_outcome (alts q) i bs k
  | .guard _ _ x, i, bs, k =>
    passes_guard (bindK_passes bs k i) (bindK_outcome x i bs k)
  | .fail, i, bs, k =>
    passes_fail (bindK_passes bs k i)
  | .cut, i, bs, k =>
    passes_cut (bindK_passes bs k i)

/-- `unifyConst c b`: the constant with constructor index `c` against `b`. -/
theorem unifyConst_outcome (c : Nat) :
    ∀ (b : Bool.L) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (.value (.app c [])) (gsem σ b) (Bool.L.sem σ (unifyConst c b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .false, bs, k => by
    by_cases h : c = 0
    · subst h; exact .of_cont _ _ rfl rfl [] (by simp [sat_nil]) (by simp [unifyConst_false])
    · exact .of_clash (by simp [unifyConst_false, h, Bool.L.sem]) fun x y hx hy => by
        cases hx; cases hy; intro e; cases e; exact h rfl
  | .true, bs, k => by
    by_cases h : c = 1
    · subst h; exact .of_cont _ _ rfl rfl [] (by simp [sat_nil]) (by simp [unifyConst_true])
    · exact .of_clash (by simp [unifyConst_true, h, Bool.L.sem]) fun x y hx hy => by
        cases hx; cases hy; intro e; cases e; exact h rfl
  | .hole j, bs, k =>
    .of_cont _ _ rfl rfl [(j, .ctor c 0)]
      (by rw [sat_cons, holds_ctor_zero]; simp [sat_nil, eq_comm])
      (congrArg (Bool.L.sem σ) ((unifyConst_passes bs k c).hole j))
  | .choice _ _ alts, bs, k =>
    passes_choice (unifyConst_passes bs k c) fun q => unifyConst_outcome c (alts q) bs k
  | .guard _ _ x, bs, k =>
    passes_guard (unifyConst_passes bs k c) (unifyConst_outcome c x bs k)
  | .fail, bs, k =>
    passes_fail (unifyConst_passes bs k c)
  | .cut, bs, k =>
    passes_cut (unifyConst_passes bs k c)

/-- `unifyK a b`: the main lemma. -/
theorem unifyK_outcome :
    ∀ (a b : Bool.L) (bs : Binds) (k : UnifyK),
      UnifyOutcome σ (gsem σ a) (gsem σ b) (Bool.L.sem σ (unifyK a b bs k)) bs
        (fun bs' => Bool.L.sem σ (k bs'))
  | .false, b, bs, k => unifyK_false bs k b ▸ unifyConst_outcome 0 b bs k
  | .true, b, bs, k => unifyK_true bs k b ▸ unifyConst_outcome 1 b bs k
  | .hole i, b, bs, k => by
    rw [show unifyK (.hole i) b bs k = _ from (unifyK_passes bs k b).hole i]; exact bindK_outcome b i bs k
  | .choice _ _ alts, b, bs, k =>
    (passes_choice (unifyK_passes bs k b) fun q => (unifyK_outcome (alts q) b bs k).symm).symm
  | .guard _ _ a, b, bs, k =>
    (passes_guard (unifyK_passes bs k b) (unifyK_outcome a b bs k).symm).symm
  | .fail, b, bs, k =>
    (passes_fail (unifyK_passes bs k b)).symm
  | .cut, b, bs, k =>
    (passes_cut (unifyK_passes bs k b)).symm

/-- What `unifyK_outcome` says of the call `unify s a b`. -/
private theorem unify_outcome (s : Supply) (a b : Bool.L) :
    (∀ x y, gsem σ a = .value x → gsem σ b = .value y →
      Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail) ∧
    (((gsem σ a).isValue && (gsem σ b).isValue) = Bool.false →
      Bool.L.sem σ (unify s a b) = .fail ∨
      (Bool.L.sem σ (unify s a b) = .cut ∧ (gsem σ a = .cut ∨ gsem σ b = .cut))) :=
  unify_eq s a b ▸ outcome_top s.id (unifyK_outcome a b [] (unify.done s.id))

/-- **Operand equality (untyped)** for Booleans. Coherence is not needed: Boolean
constructors have no arguments. -/
theorem unify_values (s : Supply) (a b : Bool.L) {x y : GTerm}
    (ha : gsem σ a = .value x) (hb : gsem σ b = .value y) :
    Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail :=
  (unify_outcome s a b).1 x y ha hb

theorem unify_true_iff (s : Supply) (a b : Bool.L) :
    Bool.L.sem σ (unify s a b) = .value Bool.true ↔ ∃ x, gsem σ a = .value x ∧ gsem σ b = .value x :=
  let h := unify_outcome (σ := σ) s a b
  top_true_iff h.1 h.2

theorem unify_ne_false (s : Supply) (a b : Bool.L) :
    Bool.L.sem σ (unify s a b) ≠ .value Bool.false :=
  let h := unify_outcome (σ := σ) s a b
  top_ne_false h.1 h.2

theorem unify_cut (s : Supply) (a b : Bool.L) :
    Bool.L.sem σ (unify s a b) = .cut → gsem σ a = .cut ∨ gsem σ b = .cut :=
  let h := unify_outcome (σ := σ) s a b
  top_cut h.1 h.2

/-- **Operand equality (typed)** for Booleans. -/
theorem unify_sem (s : Supply) (a b : Bool.L) {x y : Bool}
    (ha : sem σ a = .value x) (hb : sem σ b = .value y) :
    Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail := by
  rw [sem_eq_gsem] at ha hb
  obtain ⟨ga, hga, hda⟩ := Sem.decodeWith_eq_value_iff.mp ha
  obtain ⟨gb, hgb, hdb⟩ := Sem.decodeWith_eq_value_iff.mp hb
  rw [unify_values s a b hga hgb]
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left (decode_inj hda hdb), ite_eq_left rfl]
  · rw [ite_eq_right hxy, ite_eq_right]
    intro e; subst e; rw [hda] at hdb; cases hdb; exact hxy rfl

end Bool.L

/-! ## Corollaries for the review's cases (§7, priority 3) -/

/-- A ground term is never its own argument: the occurs check is sound. -/
theorem GTerm.ne_app_self (g : GTerm) (k : Nat) : g ≠ .app k [g] := by
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

/-- A valuation built from values of the root variables, coherent by construction: an
argument hole means the corresponding argument of its parent. -/
@[expose] def Valuation.ofRoots (ρ : Path → GTerm) : Valuation
  | .prog p => ρ p
  | .arg t i => nthD (Valuation.ofRoots ρ i).args t (.app 0 [])

theorem Valuation.ofRoots_coherent (ρ : Path → GTerm) : Coherent (Valuation.ofRoots ρ) := by
  intro i t h
  show _ = nthD (Valuation.ofRoots ρ i).args t _
  rw [nthD, nth_eq, List.getElem?_eq_getElem h]
  rfl

namespace N.L

variable {σ : Valuation}

/-- Self-unification succeeds on any operand with a value, a hole in particular. -/
theorem unify_self (hσ : Coherent σ) (s : Supply) (a : N.L) {x : GTerm}
    (ha : gsem σ a = .value x) : Bool.L.sem σ (unify s a a) = .value Bool.true := by
  rw [unify_values hσ s a a ha ha, ite_eq_left rfl]

/-- A cycle `x =:= succ x` has no solution under any coherent valuation. -/
theorem unify_cycle (hσ : Coherent σ) (s : Supply) (i : ID) :
    Bool.L.sem σ (unify s (hole i) (succ (hole i))) = .fail := by
  rw [unify_values hσ s (hole i) (succ (hole i)) rfl (Sem.map_value ..), ite_eq_right (GTerm.ne_app_self _ _)]

/-- Two variables unify exactly when the valuation gives them the same value. -/
theorem unify_alias (hσ : Coherent σ) (s : Supply) (i j : ID) :
    Bool.L.sem σ (unify s (hole i) (hole j)) = if σ i = σ j then .value Bool.true else .fail :=
  unify_values hσ s _ _ rfl rfl

/-- A variable against a successor: the variable must be that successor, which coherence
expresses through its argument hole. -/
theorem unify_hole_succ (hσ : Coherent σ) (s : Supply) (i : ID) (b : N.L) {y : GTerm}
    (hb : gsem σ b = .value y) :
    Bool.L.sem σ (unify s (hole i) (succ b)) =
      if σ i = .app 1 [y] then .value Bool.true else .fail :=
  unify_values hσ s _ _ rfl (by simp [gsem, hb])

/-- A shared choice unifies with itself under every valuation that picks a branch. -/
theorem unify_shared_choice (hσ : Coherent σ) (s : Supply) (i : ID) (ars : List Nat)
    (alts : Nat → N.L) {x : GTerm} (ha : gsem σ (.choice i ars alts) = .value x) :
    Bool.L.sem σ (unify s (N.L.choice i ars alts) (N.L.choice i ars alts)) = .value Bool.true :=
  unify_self hσ s _ ha

end N.L

end KicsLean
