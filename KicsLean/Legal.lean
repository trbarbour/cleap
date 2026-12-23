import KicsLean.AtomGuard
import KicsLean.PairField
theorem CleapLibraryModule.KicsLean.Legal.runtime : True := trivial

/-!
# KicsLean.Legal: legality of atom references, generic over the shape (step S5.1, C2)

doc/TASK-S5.md, A2/A3, with Fable's design (REPORT-S5); restated per reference in step S10
(doc/TASK-S10.md, X1–X9). The reference premise of the derivation (`RefsLegal`, in
`KicsLean.Derive`) asks that every atom posted at a branch is prepared there, not refused
(`preparePost`, step S9). Goodness and typing say nothing about atom references (A1: they stay
unchanged), so legality is a predicate of its own, shaped like goodness (`ScopeShape.SW`):

* `AtomLegal S Γ a` (**X1**, step S10): each reference has the type code of numbers and is
  justified on its own (`RefJust`): in scope `Γ`, or along a path of single-constructor parents
  (`SolePath`), which the preparation opens. `AtomRefs S Γ a` (every reference in scope, step S5)
  is the special case (`AtomRefs.legal`). `atomCheck` decides X1 with the diagnostics of X4 (a dead
  field before a wrong type, naming the reference); `AtomLegal.of_check` (X5);
* `N.L.Legal S Γ t`, `Bool.L.Legal S Γ t`: every choice ID is in scope (the choice extends the
  scope for its alternatives), every hole is in scope with its type's code, an atom
  guard carries `AtomLegal`, and a **binding guard** (`=:=`, `.guard g (.bind bs) x`) is legal when
  its body is (step S7.3, X6, Z7). Since the switch (S7.2) the search admits references by
  reachability (`Reach`), and an assumption keeps every reachable ID reachable
  (`DecisionMap.Reach.extends`, `bind_rule_sound`), so a binding guard needs no premise. A hole
  stays in scope: a projection of an unopened pair is legal as an operand of `atom!` only
  (`OpsLegal.proj`), since a match on it would choose at an ID the search can't reach;
* `LegalShape`: the class the generated proofs are stated over (`LegalS S Γ t`), with weakening
  and the extra constructors; `KLG` continuations; the per-construct lemmas the walker composes:
  `N.L.narrow_lg`, `Bool.L.narrow_lg`, `ensure.L_lg`, `linAtom_lg`, and for `=:=`
  `N.L.unify_lg`, `Bool.L.unify_lg` (generated as `T.L.unify_lg`);
* `N.L.Legal.probe`, `Bool.L.Legal.probe`: at a branch whose map decides the scope (`ScopeIn`),
  every post or clash the probe reaches has an atom legal in a scope the map decides;
* **X2, Z2** `AtomLegal.prepare`: the fold over the references; at a valid branch whose map decides
  the scope, the preparation does not refuse, and every reference is reachable in its result;
* **X3, Z3** `LegalProbe`: the class of the bridge, restated through non-refusal; agreement with
  the statement before step S10 where every reference is in scope (`AtomRefs.prepare`,
  `prepared_eq_of_refsOK`).
-/

namespace KicsLean

/-! ## Atom references -/

/-- Every ID the atom refers to is in scope and has the type code of numbers. A structure, not a
definition: the walker treats a hypothesis by its conclusion, and would unfold a `∀`. -/
structure AtomRefs (S : TypingCtx) (Γ : Scope) (a : LinAtom) : Prop where
  refs : ∀ x ∈ a.refs, InScope Γ x ∧ typeCodeOf S x = some .nat

theorem AtomRefs.mono {S : TypingCtx} {Γ Γ' : Scope} {a : LinAtom} (hs : Scope.Sub Γ Γ')
    (h : AtomRefs S Γ a) : AtomRefs S Γ' a :=
  ⟨fun x hx => ⟨InScope.mono hs (h.refs x hx).1, (h.refs x hx).2⟩⟩

/-! ## The rule per reference (step S10.1, X1) -/

/-- **One reference is justified** (X1): it is in scope (the map decides its parent, as before
step S10), or it runs along a path of single-constructor parents (`SolePath`), which the
preparation of a post opens (`prepareID_ok_of_solePath`). -/
def RefJust (S : TypingCtx) (Γ : Scope) (x : ID) : Prop := InScope Γ x ∨ SolePath S x

theorem RefJust.mono {S : TypingCtx} {Γ Γ' : Scope} {x : ID} (hs : Scope.Sub Γ Γ')
    (h : RefJust S Γ x) : RefJust S Γ' x :=
  h.imp_left (InScope.mono hs)

/-- **X1. An atom is legal at a scope** when each reference has the type code of numbers and is
justified on its own (`RefJust`): by the scope, or by a path of single-constructor parents.
Different references of one atom may be justified in different ways (Astra's point against two
whole-atom rules: `n.0 − p.0 ≤ 0` with `n` decided and `p` an unopened pair). A structure, not a
definition, as `AtomRefs`. -/
structure AtomLegal (S : TypingCtx) (Γ : Scope) (a : LinAtom) : Prop where
  refs : ∀ x ∈ a.refs, RefJust S Γ x ∧ typeCodeOf S x = some .nat

theorem AtomLegal.mono {S : TypingCtx} {Γ Γ' : Scope} {a : LinAtom} (hs : Scope.Sub Γ Γ')
    (h : AtomLegal S Γ a) : AtomLegal S Γ' a :=
  ⟨fun x hx => ⟨(h.refs x hx).1.mono hs, (h.refs x hx).2⟩⟩

/-- Every reference in scope is the special case (step S5's rule). -/
theorem AtomRefs.legal {S : TypingCtx} {Γ : Scope} {a : LinAtom} (h : AtomRefs S Γ a) :
    AtomLegal S Γ a :=
  ⟨fun x hx => ⟨.inl (h.refs x hx).1, (h.refs x hx).2⟩⟩

/-- `InScope`, as a function. -/
def inScopeB (Γ : Scope) : ID → Bool
  | .prog _ => true
  | .arg t p => inScopeB Γ p && Γ.any fun e => e.1 == p && decide (t < e.2)

theorem inScopeB_sound (Γ : Scope) (x : ID) (h : inScopeB Γ x = true) : InScope Γ x := by
  induction x with
  | prog _ => trivial
  | arg t p ih =>
    simp only [inScopeB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hp, ⟨q, a⟩, hm, hq, ht⟩ := h
    cases hq
    exact ⟨ih hp, a, hm, ht⟩

/-- **X4, the walk's diagnostics.** The first reference that no scope justifies and no opening can
supply (a dead field), otherwise the first reference that is not a number (a wrong type);
`none` when the atom is legal. Two passes, dead fields first, as the search's reason
(`refusalOf`: a dead field if any reference's walk fails, otherwise a wrong type), so the walk and
the search name the same reason (Fable's ruling on S10). -/
def atomCheck (S : TypingCtx) (Γ : Scope) (a : LinAtom) : Option (RefusalReason × ID) :=
  match a.refs.find? (fun x => !(inScopeB Γ x || solePathB S x)) with
  | some x => some (.deadField, x)
  | none => match a.refs.find? (fun x => !(typeCodeOf S x == some .nat)) with
    | some x => some (.wrongType, x)
    | none => none

/-- **X5. The check decides X1** (soundness, the direction the walk uses). -/
theorem AtomLegal.of_check {S : TypingCtx} {Γ : Scope} {a : LinAtom}
    (h : atomCheck S Γ a = none) : AtomLegal S Γ a := by
  unfold atomCheck at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      refine ⟨fun x hx => ⟨?_, ?_⟩⟩
      · have := List.find?_eq_none.mp h1 x hx
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at this
        cases hb : inScopeB Γ x
        · cases hs : solePathB S x
          · simp_all
          · exact .inr (solePathB_sound S x hs)
        · exact .inl (inScopeB_sound Γ x hb)
      · have := List.find?_eq_none.mp h2 x hx
        simpa using this

/-! ## The reference types -/

/-- Legal `N.L` terms. -/
inductive N.L.Legal (S : TypingCtx) : Scope → N.L → Prop
  | zero {Γ : Scope} : N.L.Legal S Γ .zero
  | succ {Γ : Scope} {x : N.L} : N.L.Legal S Γ x → N.L.Legal S Γ (.succ x)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → N.L} : InScope Γ i →
      (∀ k a, nth ars k = some a → N.L.Legal S ((i, a) :: Γ) (alts k)) →
      N.L.Legal S Γ (.choice i ars alts)
  | fail {Γ : Scope} : N.L.Legal S Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → typeCodeOf S i = some .nat → N.L.Legal S Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {a : LinAtom} {x : N.L} : AtomLegal S Γ a → N.L.Legal S Γ x →
      N.L.Legal S Γ (.guard g (.atom a) x)
  /-- **The bind-guard rule (step S7, X6).** A guard on a unification keeps the scope: an ID in
  scope before the assumption is reachable after it (`Reach.extends`), so the body's references are
  checked in the same scope. -/
  | bind {Γ : Scope} {g : ID} {bs : Binds} {x : N.L} : N.L.Legal S Γ x →
      N.L.Legal S Γ (.guard g (.bind bs) x)
  | cut {Γ : Scope} : N.L.Legal S Γ .cut

theorem N.L.Legal.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : N.L} (hs : Scope.Sub Γ Γ')
    (h : N.L.Legal S Γ t) : N.L.Legal S Γ' t := by
  induction h generalizing Γ' with
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hs)
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi hc => exact .hole (InScope.mono hs hi) hc
  | guard ha _ ih => exact .guard (ha.mono hs) (ih hs)
  | bind _ ih => exact .bind (ih hs)
  | cut => exact .cut

/-- Legal `Bool.L` terms. -/
inductive Bool.L.Legal (S : TypingCtx) : Scope → Bool.L → Prop
  | false {Γ : Scope} : Bool.L.Legal S Γ .false
  | true {Γ : Scope} : Bool.L.Legal S Γ .true
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : InScope Γ i →
      (∀ k a, nth ars k = some a → Bool.L.Legal S ((i, a) :: Γ) (alts k)) →
      Bool.L.Legal S Γ (.choice i ars alts)
  | fail {Γ : Scope} : Bool.L.Legal S Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → typeCodeOf S i = some .bool →
      Bool.L.Legal S Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {a : LinAtom} {x : Bool.L} : AtomLegal S Γ a → Bool.L.Legal S Γ x →
      Bool.L.Legal S Γ (.guard g (.atom a) x)
  /-- The bind-guard rule (as `N.L.Legal.bind`). -/
  | bind {Γ : Scope} {g : ID} {bs : Binds} {x : Bool.L} : Bool.L.Legal S Γ x →
      Bool.L.Legal S Γ (.guard g (.bind bs) x)
  | cut {Γ : Scope} : Bool.L.Legal S Γ .cut

theorem Bool.L.Legal.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : Bool.L} (hs : Scope.Sub Γ Γ')
    (h : Bool.L.Legal S Γ t) : Bool.L.Legal S Γ' t := by
  induction h generalizing Γ' with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi hc => exact .hole (InScope.mono hs hi) hc
  | guard ha _ ih => exact .guard (ha.mono hs) (ih hs)
  | bind _ ih => exact .bind (ih hs)
  | cut => exact .cut

/-! ## The class -/

/-- Lifted types whose terms can be legal: the predicate, weakening, and the extra constructors
(as `ScopeShape`, with an atom guard only). -/
class LegalShape (L : Type) [NonDet L] where
  /-- `LG S Γ t`: `t` is legal in scope `Γ` under the typing context `S`. -/
  LG : TypingCtx → Scope → L → Prop
  weaken : ∀ {S : TypingCtx} {Γ Γ' : Scope} {t : L}, Scope.Sub Γ Γ' → LG S Γ t → LG S Γ' t
  choice : ∀ {S : TypingCtx} {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → L}, InScope Γ i →
    (∀ k a, nth ars k = some a → LG S ((i, a) :: Γ) (alts k)) → LG S Γ (NonDet.choice i ars alts)
  fail : ∀ {S : TypingCtx} {Γ : Scope}, LG S Γ (NonDet.fail : L)
  cut : ∀ {S : TypingCtx} {Γ : Scope}, LG S Γ (NonDet.cut : L)
  guard : ∀ {S : TypingCtx} {Γ : Scope} {g : ID} {a : LinAtom} {x : L}, AtomLegal S Γ a →
    LG S Γ x → LG S Γ (NonDet.guard g (.atom a) x)
  /-- The bind-guard rule (step S7, X6). -/
  bind : ∀ {S : TypingCtx} {Γ : Scope} {g : ID} {bs : Binds} {x : L},
    LG S Γ x → LG S Γ (NonDet.guard g (.bind bs) x)

instance : LegalShape N.L := ⟨N.L.Legal, N.L.Legal.weaken, .choice, .fail, .cut, .guard, .bind⟩

instance : LegalShape Bool.L :=
  ⟨Bool.L.Legal, Bool.L.Legal.weaken, .choice, .fail, .cut, .guard, .bind⟩

section Generic

variable {A R : Type} [NonDet R] [LegalShape R]

/-- A legal term, generically (the walker's goal form). -/
abbrev LegalS (S : TypingCtx) (Γ : Scope) (t : R) : Prop := LegalShape.LG S Γ t

/-- Weakening a legal term to a larger scope (same argument order as `GoodS.weaken`). -/
theorem LegalS.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : R} (h : Scope.Sub Γ Γ')
    (ht : LegalS S Γ t) : LegalS S Γ' t :=
  LegalShape.weaken h ht

theorem LegalS.fail {S : TypingCtx} {Γ : Scope} : LegalS S Γ (NonDet.fail : R) := LegalShape.fail

theorem LegalS.cut {S : TypingCtx} {Γ : Scope} : LegalS S Γ (NonDet.cut : R) := LegalShape.cut

theorem LegalS.choice {S : TypingCtx} {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → R}
    (hi : InScope Γ i) (h : ∀ k a, nth ars k = some a → LegalS S ((i, a) :: Γ) (alts k)) :
    LegalS S Γ (NonDet.choice i ars alts) := LegalShape.choice hi h

theorem LegalS.guard {S : TypingCtx} {Γ : Scope} {g : ID} {a : LinAtom} {x : R}
    (ha : AtomLegal S Γ a) (hx : LegalS S Γ x) : LegalS S Γ (NonDet.guard g (.atom a) x) :=
  LegalShape.guard ha hx

theorem LegalS.bind {S : TypingCtx} {Γ : Scope} {g : ID} {bs : Binds} {x : R}
    (hx : LegalS S Γ x) : LegalS S Γ (NonDet.guard g (.bind bs) x) :=
  LegalShape.bind hx

/-- A continuation legal in every scope containing `Γ`, on arguments legal there (`G`). -/
def KLG (G : Scope → A → Prop) (S : TypingCtx) (Γ : Scope) (k : A → R) : Prop :=
  ∀ Γ', Scope.Sub Γ Γ' → ∀ t, G Γ' t → LegalS S Γ' (k t)

theorem KLG.mono {G : Scope → A → Prop} {S : TypingCtx} {Γ Γ' : Scope} {k : A → R}
    (hk : KLG G S Γ k) (h : Scope.Sub Γ Γ') : KLG G S Γ' k :=
  fun Γ'' h' t ht => hk Γ'' (h.trans h') t ht

theorem cutK_lg (G : Scope → A → Prop) (S : TypingCtx) (Γ : Scope) : KLG G S Γ (cutK : A → R) :=
  fun _ _ _ _ => LegalShape.cut

/-- A child ID of a number-typed ID is number-typed. -/
theorem typeCodeOf_child_nat {S : TypingCtx} {i : ID} (h : typeCodeOf S i = some .nat) :
    typeCodeOf S (i.child 0) = some .nat := by
  show (typeCodeOf S i).bind (·.field 0) = _
  rw [h]; rfl

/-- **Narrowing a number hole** is legal when the hole is in scope with the type code of numbers
and the continuation is legal on legal arguments in the extended scope. -/
theorem N.L.narrow_lg {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i)
    (hc : typeCodeOf S i = some .nat) {k : N.L → R}
    (hk : ∀ a t, N.L.Legal S ((i, a) :: Γ) t → LegalS S ((i, a) :: Γ) (k t)) :
    LegalS S Γ (N.L.narrow i k) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .zero
  | 1, h =>
    cases h
    exact hk _ _ (.succ (.hole ⟨InScope.cons _ hi, 1, List.mem_cons_self, Nat.zero_lt_one⟩
      (typeCodeOf_child_nat hc)))

/-- **Narrowing a Boolean hole** is legal when the hole is in scope. -/
theorem Bool.L.narrow_lg {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : Bool.L → R}
    (hk : ∀ a t, Bool.L.Legal S ((i, a) :: Γ) t → LegalS S ((i, a) :: Γ) (k t)) :
    LegalS S Γ (Bool.L.narrow i k) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .false
  | 1, h => cases h; exact hk _ _ .true

/-- The body of `ensure · x` at any legal result type. -/
theorem ensure.G_lg {S : TypingCtx} {x : R} {k : Bool.L → R} {Γ : Scope} {b : Bool.L}
    (hb : Bool.L.Legal S Γ b) : LegalS S Γ x → KLG (Bool.L.Legal S) S Γ k →
      LegalS S Γ (ensure.G x k b) := by
  induction hb with
  | false => intro _ _; exact LegalShape.fail
  | true => intro hx _; exact hx
  | choice hi _ ih =>
    intro hx hk
    exact LegalShape.choice hi fun q a hq =>
      ih q a hq (hx.weaken (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _; exact LegalShape.fail
  | hole hi _ =>
    intro _ hk
    exact Bool.L.narrow_lg hi fun _ t ht => hk _ (Scope.Sub.choice _ _) t ht
  | guard ha _ ih => intro hx hk; exact LegalShape.guard ha (ih hx hk)
  | bind _ ih => intro hx hk; exact LegalShape.bind (ih hx hk)
  | cut => intro _ _; exact LegalShape.cut

theorem ensure.L_lg' : ∀ (n : Nat) {S : TypingCtx} {Γ : Scope} {b : Bool.L} {x : R},
    Bool.L.Legal S Γ b → LegalS S Γ x → LegalS S Γ (ensure.L n b x)
  | 0, S, Γ, _, _, hb, hx => ensure.G_lg hb hx (cutK_lg _ S Γ)
  | n + 1, _, _, _, _, hb, hx =>
    ensure.G_lg hb hx fun _ h _ ht => ensure.L_lg' n ht (hx.weaken h)

/-- **`&>`** at any legal result type, at every fuel, in the walker's form. -/
theorem ensure.L_lg (n : Nat) {S : TypingCtx} {Γ : Scope} {b : Bool.L} {x : R}
    (hb : LegalS S Γ b) (hx : LegalS S Γ x) : LegalS S Γ (ensure.L n b x) :=
  ensure.L_lg' n hb hx

end Generic

/-! ## `atom!` -/

/-- The terms collected so far are legal references: justified (in scope, or along a path of
single-constructor parents, X1), of number type. -/
def TermsLegal (S : TypingCtx) (Γ : Scope) (ts : List (ID × Int)) : Prop :=
  ∀ e ∈ ts, RefJust S Γ e.1 ∧ typeCodeOf S e.1 = some .nat

theorem TermsLegal.mono {S : TypingCtx} {Γ Γ' : Scope} {ts : List (ID × Int)}
    (hs : Scope.Sub Γ Γ') (h : TermsLegal S Γ ts) : TermsLegal S Γ' ts :=
  fun e he => ⟨(h e he).1.mono hs, (h e he).2⟩

theorem TermsLegal.snoc {S : TypingCtx} {Γ : Scope} {ts : List (ID × Int)} {i : ID} {c : Int}
    (h : TermsLegal S Γ ts) (hi : RefJust S Γ i) (hc : typeCodeOf S i = some .nat) :
    TermsLegal S Γ (ts ++ [(i, c)]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · cases List.mem_singleton.mp he; exact ⟨hi, hc⟩

/-- A continuation of an atom that is legal in every larger scope on legal terms. -/
def LKLG (S : TypingCtx) (Γ : Scope) (k : LinK) : Prop :=
  ∀ Γ', Scope.Sub Γ Γ' → ∀ ts k0, TermsLegal S Γ' ts → Bool.L.Legal S Γ' (k ts k0)

theorem LKLG.mono {S : TypingCtx} {Γ Γ' : Scope} {k : LinK} (hk : LKLG S Γ k)
    (h : Scope.Sub Γ Γ') : LKLG S Γ' k :=
  fun Γ'' h' => hk Γ'' (h.trans h')

theorem linK_lg (c : Int) {S : TypingCtx} {Γ : Scope} {a : N.L} (ha : N.L.Legal S Γ a) :
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, TermsLegal S Γ ts → LKLG S Γ k →
      Bool.L.Legal S Γ (N.L.linK c a ts k0 k) := by
  induction ha with
  | zero => intro _ _ _ hts hk; exact hk _ (.refl _) _ _ hts
  | succ _ ih => intro _ _ _ hts hk; exact ih hts hk
  | choice hi _ ih =>
    intro _ _ _ hts hk
    exact .choice hi fun q a hq =>
      ih q a hq (hts.mono (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _ _; exact .fail
  | hole hi hc => intro _ _ _ hts hk; exact hk _ (.refl _) _ _ (hts.snoc (.inl hi) hc)
  | guard ha _ ih => intro _ _ _ hts hk; exact .guard ha (ih hts hk)
  | bind _ ih => intro _ _ _ hts hk; exact .bind (ih hts hk)
  | cut => intro _ _ _ _ _; exact .cut

/-- Each operand of an `atom!` is legal (the walker's form, as `OpsGoodS`). Since step S10 an
operand may also be a **projection**: a hole whose path runs through single-constructor parents
(`proj`, X1), which no scope need contain; the walk closes its two premises by evaluation (X5).
A projection is an operand only: it is not a legal number term (`N.L.Legal.hole` keeps the scope),
since a match on it would choose at an ID that the search can't reach (Fable's ruling on S10). -/
inductive OpsLegal (S : TypingCtx) (Γ : Scope) : List (Int × N.L) → Prop
  | nil : OpsLegal S Γ []
  | cons {c : Int} {a : N.L} {ops : List (Int × N.L)} :
      LegalS S Γ a → OpsLegal S Γ ops → OpsLegal S Γ ((c, a) :: ops)
  | proj {c : Int} {x : ID} {ops : List (Int × N.L)} : solePathB S x = true →
      typeCodeOf S x = some .nat → OpsLegal S Γ ops → OpsLegal S Γ ((c, .hole x) :: ops)

theorem OpsLegal.mono {S : TypingCtx} {Γ Γ' : Scope} (hs : Scope.Sub Γ Γ') :
    ∀ {ops : List (Int × N.L)}, OpsLegal S Γ ops → OpsLegal S Γ' ops
  | _, .nil => .nil
  | _, .cons ha hops => .cons (N.L.Legal.weaken hs ha) (hops.mono hs)
  | _, .proj hx hc hops => .proj hx hc (hops.mono hs)

theorem linOps_lg {S : TypingCtx} : ∀ {ops : List (Int × N.L)} {Γ : Scope}, OpsLegal S Γ ops →
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, TermsLegal S Γ ts → LKLG S Γ k →
      Bool.L.Legal S Γ (linOps ops ts k0 k)
  | [], _, _, _, _, _, hts, hk => hk _ (.refl _) _ _ hts
  | (c, _) :: _, _, .cons ha hops, _, _, _, hts, hk => by
    simp only [linOps]
    exact linK_lg c ha hts fun Γ' h ts' k0' hts' => linOps_lg (hops.mono h) hts' (hk.mono h)
  | (c, .hole x) :: _, _, .proj hx hc hops, _, _, _, hts, hk => by
    simp only [linOps, N.L.linK]
    exact linOps_lg hops (hts.snoc (.inr (solePathB_sound S x hx)) hc) hk

/-- **`atom!` is legal** when its operands are: the one atom guard it emits refers only to the
operands' holes. -/
theorem linAtom_lg (s : Supply) (rel : LinRel) {S : TypingCtx} {Γ : Scope}
    {ops : List (Int × N.L)} (hops : OpsLegal S Γ ops) (k : Int) :
    LegalS S Γ (linAtom s rel ops k) :=
  linOps_lg hops (fun _ h => nomatch h) fun _ _ ts _ hts =>
    .guard ⟨fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hts e he⟩ .true

/-! ## `=:=` (step S7, X6) -/

/-- A unification continuation is legal: given any collected bindings, it returns a legal term in
every larger scope. The bindings carry no legality obligation: the bind-guard rule keeps the scope. -/
def KLU (S : TypingCtx) (Γ : Scope) (k : UnifyK) : Prop :=
  ∀ Γ' bs, Scope.Sub Γ Γ' → Bool.L.Legal S Γ' (k bs)

theorem KLU.mono {S : TypingCtx} {Γ Γ' : Scope} {k : UnifyK} (hk : KLU S Γ k)
    (h : Scope.Sub Γ Γ') : KLU S Γ' k :=
  fun Γ'' bs h' => hk Γ'' bs (h.trans h')

theorem unify.done_lg (g : ID) (S : TypingCtx) (Γ : Scope) : KLU S Γ (unify.done g) := by
  intro Γ' bs _
  unfold unify.done
  split
  · exact .true
  · exact .bind .true

namespace N.L

theorem bindK_lg {S : TypingCtx} {Γ : Scope} {b : N.L} (hb : N.L.Legal S Γ b) :
    ∀ {i : ID} {bs : Binds} {k : UnifyK}, KLU S Γ k → Bool.L.Legal S Γ (N.L.bindK i b bs k) := by
  induction hb with
  | zero => intro _ _ _ hk; exact hk _ _ (.refl _)
  | succ _ ih => intro _ _ _ hk; exact ih hk
  | choice hj _ ih =>
    intro _ _ _ hk
    exact .choice hj fun q a hq => ih q a hq (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _; exact .fail
  | hole =>
    intro i bs k hk
    simp only [N.L.bindK]
    split
    · exact hk _ _ (.refl _)
    · exact hk _ _ (.refl _)
  | guard ha _ ih => intro _ _ _ hk; exact .guard ha (ih hk)
  | bind _ ih => intro _ _ _ hk; exact .bind (ih hk)
  | cut => intro _ _ _ _; exact .cut

theorem unifyZero_lg {S : TypingCtx} {Γ : Scope} {b : N.L} (hb : N.L.Legal S Γ b) :
    ∀ {bs : Binds} {k : UnifyK}, KLU S Γ k → Bool.L.Legal S Γ (N.L.unifyZero b bs k) := by
  induction hb with
  | zero => intro _ _ hk; exact hk _ _ (.refl _)
  | succ _ _ => intro _ _ _; exact .fail
  | choice hj _ ih =>
    intro _ _ hk
    exact .choice hj fun q a hq => ih q a hq (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _; exact .fail
  | hole => intro _ _ hk; exact hk _ _ (.refl _)
  | guard ha _ ih => intro _ _ hk; exact .guard ha (ih hk)
  | bind _ ih => intro _ _ hk; exact .bind (ih hk)
  | cut => intro _ _ _; exact .cut

theorem unifySucc_lg {S : TypingCtx} {rec : N.L → Binds → UnifyK → Bool.L} {a : N.L} {Γ : Scope}
    {b : N.L} (hb : N.L.Legal S Γ b) :
    (∀ Γ' b bs k, Scope.Sub Γ Γ' → N.L.Legal S Γ' b → KLU S Γ' k →
      Bool.L.Legal S Γ' (rec b bs k)) → N.L.Legal S Γ a →
    ∀ {bs : Binds} {k : UnifyK}, KLU S Γ k → Bool.L.Legal S Γ (N.L.unifySucc rec a b bs k) := by
  induction hb with
  | zero => intro _ _ _ _ _; exact .fail
  | succ hx _ =>
    intro hrec _ bs k hk
    exact hrec _ _ bs k (.refl _) hx hk
  | choice hj _ ih =>
    intro hrec ha bs k hk
    exact .choice hj fun q c hq => ih q c hq
      (fun Γ' b bs k h => hrec Γ' b bs k ((Scope.Sub.choice _ _).trans h))
      (ha.weaken (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _ _; exact .fail
  | hole =>
    intro _ ha _ _ hk
    exact bindK_lg (.succ ha) hk
  | guard hc _ ih =>
    intro hrec ha bs k hk
    exact .guard hc (ih hrec ha hk)
  | bind _ ih =>
    intro hrec ha bs k hk
    exact .bind (ih hrec ha hk)
  | cut => intro _ _ _ _ _; exact .cut

theorem unifyK_lg {S : TypingCtx} {Γ : Scope} {a : N.L} (ha : N.L.Legal S Γ a) :
    ∀ {Γ' : Scope}, Scope.Sub Γ Γ' → ∀ {b : N.L} {bs : Binds} {k : UnifyK},
      N.L.Legal S Γ' b → KLU S Γ' k → Bool.L.Legal S Γ' (N.L.unifyK a b bs k) := by
  induction ha with
  | zero => intro _ _ _ _ _ hb hk; exact unifyZero_lg hb hk
  | succ hx ih =>
    intro Γ' h b bs k hb hk
    exact unifySucc_lg hb (fun Γ'' b bs k h' hb' hk' => ih (h.trans h') hb' hk')
      (hx.weaken h) hk
  | choice hi _ ih =>
    intro Γ' h b bs k hb hk
    exact .choice (InScope.mono h hi) fun q c hq => ih q c hq (h.cons _)
      (hb.weaken (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _ _ _ _; exact .fail
  | hole =>
    intro Γ' h b bs k hb hk
    exact bindK_lg hb hk
  | guard hc _ ih =>
    intro Γ' h b bs k hb hk
    exact .guard (hc.mono h) (ih h hb hk)
  | bind _ ih =>
    intro Γ' h b bs k hb hk
    exact .bind (ih h hb hk)
  | cut => intro _ _ _ _ _ _ _; exact .cut

/-- **`=:=` on `N.L` is legal** when its operands are (step S7, X6): every guard it emits is a bind
guard, which keeps the scope, or a guard of an operand. -/
theorem unify_lg (s : Supply) {S : TypingCtx} {Γ : Scope} {a b : N.L} (ha : N.L.Legal S Γ a)
    (hb : N.L.Legal S Γ b) : Bool.L.Legal S Γ (unify s a b) :=
  unifyK_lg ha (.refl _) hb (unify.done_lg _ S Γ)

end N.L

namespace Bool.L

theorem bindK_lg {S : TypingCtx} {Γ : Scope} {b : Bool.L} (hb : Bool.L.Legal S Γ b) :
    ∀ {i : ID} {bs : Binds} {k : UnifyK}, KLU S Γ k → Bool.L.Legal S Γ (Bool.L.bindK i b bs k) := by
  induction hb with
  | false => intro _ _ _ hk; exact hk _ _ (.refl _)
  | true => intro _ _ _ hk; exact hk _ _ (.refl _)
  | choice hj _ ih =>
    intro _ _ _ hk
    exact .choice hj fun q a hq => ih q a hq (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _; exact .fail
  | hole =>
    intro i bs k hk
    simp only [Bool.L.bindK]
    split
    · exact hk _ _ (.refl _)
    · exact hk _ _ (.refl _)
  | guard ha _ ih => intro _ _ _ hk; exact .guard ha (ih hk)
  | bind _ ih => intro _ _ _ hk; exact .bind (ih hk)
  | cut => intro _ _ _ _; exact .cut

theorem unifyConst_lg (c : Nat) {S : TypingCtx} {Γ : Scope} {b : Bool.L} (hb : Bool.L.Legal S Γ b) :
    ∀ {bs : Binds} {k : UnifyK}, KLU S Γ k → Bool.L.Legal S Γ (Bool.L.unifyConst c b bs k) := by
  induction hb with
  | false =>
    intro _ _ hk
    simp only [Bool.L.unifyConst]
    split
    · exact hk _ _ (.refl _)
    · exact .fail
  | true =>
    intro _ _ hk
    simp only [Bool.L.unifyConst]
    split
    · exact hk _ _ (.refl _)
    · exact .fail
  | choice hj _ ih =>
    intro _ _ hk
    exact .choice hj fun q a hq => ih q a hq (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _; exact .fail
  | hole => intro _ _ hk; exact hk _ _ (.refl _)
  | guard ha _ ih => intro _ _ hk; exact .guard ha (ih hk)
  | bind _ ih => intro _ _ hk; exact .bind (ih hk)
  | cut => intro _ _ _; exact .cut

theorem unifyK_lg {S : TypingCtx} {Γ : Scope} {a : Bool.L} (ha : Bool.L.Legal S Γ a) :
    ∀ {Γ' : Scope}, Scope.Sub Γ Γ' → ∀ {b : Bool.L} {bs : Binds} {k : UnifyK},
      Bool.L.Legal S Γ' b → KLU S Γ' k → Bool.L.Legal S Γ' (Bool.L.unifyK a b bs k) := by
  induction ha with
  | false => intro _ _ _ _ _ hb hk; exact unifyConst_lg 0 hb hk
  | true => intro _ _ _ _ _ hb hk; exact unifyConst_lg 1 hb hk
  | choice hi _ ih =>
    intro Γ' h b bs k hb hk
    exact .choice (InScope.mono h hi) fun q c hq => ih q c hq (h.cons _)
      (hb.weaken (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _ _ _ _; exact .fail
  | hole =>
    intro Γ' h b bs k hb hk
    exact bindK_lg hb hk
  | guard hc _ ih =>
    intro Γ' h b bs k hb hk
    exact .guard (hc.mono h) (ih h hb hk)
  | bind _ ih =>
    intro Γ' h b bs k hb hk
    exact .bind (ih h hb hk)
  | cut => intro _ _ _ _ _ _ _; exact .cut

/-- **`=:=` on `Bool.L` is legal** when its operands are. -/
theorem unify_lg (s : Supply) {S : TypingCtx} {Γ : Scope} {a b : Bool.L} (ha : Bool.L.Legal S Γ a)
    (hb : Bool.L.Legal S Γ b) : Bool.L.Legal S Γ (unify s a b) :=
  unifyK_lg ha (.refl _) hb (unify.done_lg _ S Γ)

end Bool.L

/-! ## The probe of a legal term (the bridge's per-type part) -/

/-- An ID in scope of a map without aliases that decides the scope is live (`scopedInB`). -/
theorem scopedInB_of_scope {D : DecisionMap} {Γ : Scope} (hA : D.hasAlias = false)
    (hΓ : ScopeIn D Γ) : ∀ {x : ID}, InScope Γ x → D.scopedInB x = true
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, a, hm, ht⟩ => by
    obtain ⟨k, hk⟩ := hΓ p a hm
    rw [DecisionMap.decision, canon_noAlias hA] at hk
    have hmem := DecisionMap.lookup_mem hk
    simp only [DecisionMap.scopedInB, scopedInB_of_scope hA hΓ hp, Bool.true_and, List.any_eq_true]
    exact ⟨_, hmem, by simp [ht]⟩

/-- The references of an atom legal in a scope that the map decides pass `refsOK`: an ID in scope
is reachable (`InScope.reach`), aliases or not (step S7, X5: the alias-free premise of step S5 is
dropped for admission). -/
theorem AtomRefs.refsOK {S : TypingCtx} {Γ : Scope} {a : LinAtom} (h : AtomRefs S Γ a)
    {D : DecisionMap} (hΓ : ScopeIn D Γ) : a.refsOK S D = true :=
  LinAtom.refsOK_of fun x hx => ⟨InScope.reach hΓ (h.refs x hx).1, (h.refs x hx).2⟩

/-- A decided choice: the branch the map picks extends the scope with the decision's arity. -/
theorem ScopeIn.pick {D : DecisionMap} {Γ : Scope} (hΓ : ScopeIn D Γ)
    {i : ID} {d : Decision} (hd : D.lookup (D.canon i) = some d) {ars : List Nat} {k : Nat}
    (hk : d.pick ars = some k) : ∃ a, nth ars k = some a ∧ ScopeIn D ((i, a) :: Γ) := by
  match d, hk with
  | .ctor k' a, hk =>
    simp only [Decision.pick] at hk
    split at hk
    · cases hk
      refine ⟨a, ‹_›, fun p a' hm => ?_⟩
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        exact ⟨k, by rw [DecisionMap.decision, hd]⟩
      · exact hΓ p a' hm
    · cases hk

theorem Decision.pick_some {d : Decision} {ars : List Nat} {k : Nat} (h : d.pick ars = some k) :
    ∃ a, nth ars k = some a := by
  match d, h with
  | .ctor k' a, h =>
    simp only [Decision.pick] at h
    split at h
    · cases h; exact ⟨a, ‹_›⟩
    · cases h

theorem N.L.resolve_ne_assume' (D : DecisionMap) :
    ∀ (f : Nat) (i : ID) (j : ID) (D' : DecisionMap), N.L.resolve D f i ≠ .assume j D'
  | 0, _, _, _ => by simp [resolve]
  | f + 1, i, j, D' => by
    simp only [resolve]
    split
    · simp
    · simp
    · have := N.L.resolve_ne_assume' D f (i.child 0) j D'
      cases h : N.L.resolve D f (i.child 0) <;> simp_all [Probe.map]
    · simp

theorem BProbe.map_eq_postOrClash {γ δ : Type} {f : γ → δ} {q : BProbe γ} {g : ID} {a : LinAtom}
    (h : q.map f = .post g a ∨ q.map f = .clash g a) : q = .post g a ∨ q = .clash g a := by
  cases q <;> simp_all [BProbe.map]

/-- **The probe of a legal number term**: at a branch whose map decides the scope, every post or
clash it reaches passes `refsOK`. Since step S7 there is no alias-free premise: a choice reads its
ID's decision through the representative (`D.decision`), which is what `ScopeIn` speaks of, and
admission is reachability, which an ID in scope has (`InScope.reach`). At a bind guard the probe
either asks for the assumption (no post) or goes on with the body at the same branch. -/
theorem N.L.Legal.probe {S : TypingCtx} {Γ : Scope} {t : N.L} (hL : N.L.Legal S Γ t)
    {b : Branch} :
    ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (N.L.bprobe b t = .post g a ∨ N.L.bprobe b t = .clash g a) →
        ∃ Γ', ScopeIn b.map Γ' ∧ AtomLegal S Γ' a := by
  induction hL with
  | zero => intro _ _ _ h; simp [N.L.bprobe] at h
  | succ _ ih => intro hΓ _ _ h; exact ih hΓ (BProbe.map_eq_postOrClash (f := N.L.succ) (by simpa only [N.L.bprobe] using h))
  | choice _ _ ih =>
    rename_i i ars alts _ _
    intro hΓ _ _ h
    simp only [N.L.bprobe] at h
    split at h
    · simp at h
    · rename_i d hd
      split at h
      · rename_i k hk
        obtain ⟨a, ha, hΓ'⟩ := hΓ.pick hd hk
        exact ih k a ha hΓ' h
      · simp at h
  | fail => intro _ _ _ h; simp [N.L.bprobe] at h
  | hole =>
    rename_i i _ _
    intro _ _ _ h
    simp only [N.L.bprobe] at h
    rcases h with h | h <;>
      cases hr : N.L.resolve b.map (b.map.length + 1) i <;> simp [hr, BProbe.lift] at h
  | guard ha _ ih =>
    rename_i g a' x _
    intro hΓ _ _ h
    simp only [N.L.bprobe] at h
    split at h
    · rcases h with h | h <;> cases h; exact ⟨_, hΓ, ha⟩
    · split at h
      · exact ih hΓ h
      · rcases h with h | h <;> cases h; exact ⟨_, hΓ, ha⟩
  | bind _ ih =>
    intro hΓ _ _ h
    simp only [N.L.bprobe] at h
    split at h
    · exact ih hΓ h
    all_goals simp at h
  | cut => intro _ _ _ h; simp [N.L.bprobe] at h

/-- **The probe of a legal Boolean term** (as `N.L.Legal.probe`). -/
theorem Bool.L.Legal.probe {S : TypingCtx} {Γ : Scope} {t : Bool.L} (hL : Bool.L.Legal S Γ t)
    {b : Branch} :
    ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (Bool.L.bprobe b t = .post g a ∨ Bool.L.bprobe b t = .clash g a) →
        ∃ Γ', ScopeIn b.map Γ' ∧ AtomLegal S Γ' a := by
  induction hL with
  | false => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | true => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | choice _ _ ih =>
    rename_i i ars alts _ _
    intro hΓ _ _ h
    simp only [Bool.L.bprobe] at h
    split at h
    · simp at h
    · rename_i d hd
      split at h
      · rename_i k hk
        obtain ⟨a, ha, hΓ'⟩ := hΓ.pick hd hk
        exact ih k a ha hΓ' h
      · simp at h
  | fail => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | hole =>
    rename_i i _ _
    intro _ _ _ h
    simp only [Bool.L.bprobe] at h
    rcases h with h | h <;>
      cases hr : Bool.L.resolve b.map i <;> simp [hr, BProbe.lift] at h
  | guard ha _ ih =>
    intro hΓ _ _ h
    simp only [Bool.L.bprobe] at h
    split at h
    · rcases h with h | h <;> cases h; exact ⟨_, hΓ, ha⟩
    · split at h
      · exact ih hΓ h
      · rcases h with h | h <;> cases h; exact ⟨_, hΓ, ha⟩
  | bind _ ih =>
    intro hΓ _ _ h
    simp only [Bool.L.bprobe] at h
    split at h
    · exact ih hΓ h
    all_goals simp at h
  | cut => intro _ _ _ h; simp [Bool.L.bprobe] at h

/-- info: 'KicsLean.N.L.Legal.probe' depends on axioms: [propext] -/
#guard_msgs in #print axioms N.L.Legal.probe

/-- **Z7, the semantic content of the bind-guard rule.** A reference reachable at a branch's map is
reachable at every well-scoped extension of it, in particular after the assumption a bind guard asks
for (`bchildren`'s `assume` child, aliases included). -/
theorem bind_rule_sound {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (hsub : ∀ e ∈ D, e ∈ D') {x : ID} (h : D.Reach [] x) : D'.Reach [] x :=
  DecisionMap.Reach.extends hD hD' hsub h

/-! ## The fold (step S10.1, X2, Z2) -/

section Fold

open DecisionMap

variable {S : TypingCtx}

/-- **X2, the fold.** Walking references in order from a valid map `D` that extends a well-scoped
`D₀`: a reference reachable in `D₀` stays reachable in every valid extension (`Reach.extends`), so
its walk leaves the map unchanged (`prepareID_of_reach`); a reference on a path of
single-constructor parents opens its ancestors (`prepareID_ok_of_solePath`), and the result is
valid and extends `D` again (`prepareID_spec`). **The invariant** carried through the fold: the
current map is valid and contains `D₀`, so every reference justified by `D₀` (and every one
handled so far, `prepareRefs_spec`) is reachable under it. -/
theorem prepareRefs_ok_of_just {L : AtomLog} {D₀ : DecisionMap} (hW₀ : D₀.WellScoped) :
    ∀ (xs : List ID), (∀ x ∈ xs, D₀.Reach [] x ∨ SolePath S x) → ∀ {D : DecisionMap},
      Branch.Valid S ⟨D, L⟩ → (∀ e ∈ D₀, e ∈ D) → ∃ D', prepareRefs S xs D = .ok D'
  | [], _, D, _, _ => ⟨D, rfl⟩
  | x :: xs, h, D, hV, hsub => by
    have hxs : ∀ y ∈ xs, D₀.Reach [] y ∨ SolePath S y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h x List.mem_cons_self with hr | hs
    · simp only [prepareRefs, prepareID_of_reach (Reach.extends hW₀ hV.ws hsub hr)]
      exact prepareRefs_ok_of_just hW₀ xs hxs hV hsub
    · obtain ⟨D₁, h₁⟩ := prepareID_ok_of_solePath x hs hV
      obtain ⟨hV₁, -, ⟨l, hl⟩, -, -⟩ := prepareID_spec x hV h₁
      simp only [prepareRefs, h₁]
      exact prepareRefs_ok_of_just hW₀ xs hxs hV₁ fun e he => by
        rw [hl]; exact List.mem_append_right _ (hsub e he)

/-- **Z2.** On a valid branch whose map decides the scope, an atom legal by X1 is prepared, not
refused, and every reference is reachable in the result (`refsOK`, today's admission there). -/
theorem AtomLegal.prepare {b : Branch} (hV : b.Valid S) {Γ : Scope} (hΓ : ScopeIn b.map Γ)
    {a : LinAtom} (h : AtomLegal S Γ a) :
    ∃ D', preparePost S b.map a = .ok D' ∧ a.refsOK S D' = true := by
  have hV0 : Branch.Valid S ⟨b.map, []⟩ :=
    ⟨hV.ws, hV.compat, (fun _ h => nomatch h), List.nodup_nil⟩
  obtain ⟨D', hD'⟩ := prepareRefs_ok_of_just (L := []) hV.ws a.refs
    (fun x hx => (h.refs x hx).1.imp_left (InScope.reach hΓ)) hV0 (fun _ he => he)
  have hall : a.refs.all (fun x => typeCodeOf S x == some .nat) = true :=
    List.all_eq_true.mpr fun x hx => by simp [(h.refs x hx).2]
  have hp : preparePost S b.map a = .ok D' := by simp only [preparePost, hD', hall, ite_true]
  exact ⟨D', hp, (preparePost_spec (b := ⟨b.map, []⟩) (g := .prog []) hV0 rfl hp).2.1⟩

/-- **Z3, agreement (X3).** An atom whose references are all in a scope the map decides is
prepared with no opening, and passes today's admission at the map itself. -/
theorem AtomRefs.prepare {b : Branch} {Γ : Scope} (hΓ : ScopeIn b.map Γ) {a : LinAtom}
    (h : AtomRefs S Γ a) : preparePost S b.map a = .ok b.map ∧ a.refsOK S b.map = true :=
  ⟨preparePost_of_refsOK (h.refsOK hΓ), h.refsOK hΓ⟩

/-- **Z3, agreement the other way.** Where today's admission holds at the map, the prepared map is
the map: the restated conclusion and the present one say the same. -/
theorem prepared_eq_of_refsOK {D D' : DecisionMap} {a : LinAtom} (hp : preparePost S D a = .ok D')
    (h : a.refsOK S D = true) : D' = D := by
  rw [preparePost_of_refsOK h] at hp
  exact (Prep.ok.inj hp).symm

end Fold

/-! ## The class of the bridge -/

/-- **The probe of a legal term** (step S5.1, C2; S7; **restated in step S10.2**, X3): the
per-type part of the bridge from legality to `RefsLegal`. At a valid branch whose map decides the
scope, every post or clash the probe reaches is prepared, not refused, and every reference of its
atom is reachable in the result. The premise `b.Valid S` is new (the walk of a path of
single-constructor parents needs compatibility and well-scopedness); every caller has it
(`DInv.valid`). Where every reference is in scope the result is the map and `refsOK` holds there
(`AtomRefs.prepare`, `prepared_eq_of_refsOK`): the statement before step S10. -/
class LegalProbe (α : Type) {β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [LegalShape α] : Prop where
  probe : ∀ {S : TypingCtx} {Γ : Scope} {t : α} {b : Branch}, LegalS S Γ t → b.Valid S →
    ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) →
        ∃ D', preparePost S b.map a = .ok D' ∧ a.refsOK S D' = true

instance : LegalProbe N.L (β := Nat) :=
  ⟨fun hL hV hΓ _ _ h => let ⟨_, hΓ', ha⟩ := N.L.Legal.probe hL hΓ h; ha.prepare hV hΓ'⟩

instance : LegalProbe Bool.L (β := Bool) :=
  ⟨fun hL hV hΓ _ _ h => let ⟨_, hΓ', ha⟩ := Bool.L.Legal.probe hL hΓ h; ha.prepare hV hΓ'⟩

/-- **Transport** to a lifted type whose branch probe is the reference's, mapped, and whose
legality gives the reference's of the image. -/
theorem LegalProbe.ofRef {α ρ β β' : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [LegalShape α] [NonDet ρ] [Normalize ρ]
    [Semantics ρ β'] [Simulates ρ β'] [TermTyping ρ β'] [BranchTerm ρ β']
    [LegalShape ρ] [LegalProbe ρ (β := β')] (toRef : α → ρ) (ofRef : ρ → α)
    (hb : ∀ (b : Branch) (t : α), BranchProbe.bprobe b t = (BranchProbe.bprobe b (toRef t)).map ofRef)
    (hlg : ∀ {S : TypingCtx} {Γ : Scope} {t : α}, LegalS S Γ t → LegalS S Γ (toRef t)) :
    LegalProbe α (β := β) where
  probe hL hV hΓ _ _ h := by
    rw [hb] at h
    exact LegalProbe.probe (β := β') (hlg hL) hV hΓ (BProbe.map_eq_postOrClash h)

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.AtomLegal.prepare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AtomLegal.prepare
/-- info: 'KicsLean.AtomLegal.of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AtomLegal.of_check

end KicsLean
