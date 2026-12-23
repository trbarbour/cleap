import KicsLean.RigidProofs
theorem CleapLibraryModule.KicsLean.GoodGeneric.runtime : True := trivial

/-!
# KicsLean.GoodGeneric: goodness, generic over the scope shape (step E1, E1.3; decision K5)

doc/TASK-E1.md. Goodness of generated code is stated once, over `ScopeShape`: a term is good
in scope `Γ` when `ScopeShape.SW GuardOK Γ t` (for the references this is `Good`, by
`N.L.good_iff` and `Bool.L.good_iff`). The per-reference pairs `KGoodN`/`KGoodB` of step 2d are
not extended; `KSW` replaces them for generated code.

* `KSW G Γ k`: a continuation that is good in every scope containing `Γ`, on arguments good
  there (`G`). Narrowing a hole extends the scope by the hole's choice, which is why the
  larger scopes are quantified.
* The per-construct lemmas the generated proofs compose (K4): `ensure.L_sw` for `&>`, at any
  result type, `supply_inScope` for a fresh variable, and the continuation forms of `cut`.
-/

namespace KicsLean

open ScopeShape

variable {A R : Type} [NonDet R] [ScopeShape R]

/-- `Γ` is contained in `Γ` extended by a choice. -/
theorem Scope.Sub.choice (Γ : Scope) (e : ID × Nat) : Scope.Sub Γ (e :: Γ) :=
  fun _ h => List.mem_cons_of_mem _ h

/-- A good term, generically: scoped, with `GuardOK` guards (`N.L.good_iff`). -/
abbrev GoodS (Γ : Scope) (t : R) : Prop := SW GuardOK Γ t

/-- A continuation good in every scope containing `Γ`. -/
def KSW (G : Scope → A → Prop) (Γ : Scope) (k : A → R) : Prop :=
  ∀ Γ', Scope.Sub Γ Γ' → ∀ t, G Γ' t → GoodS Γ' (k t)

theorem KSW.mono {G : Scope → A → Prop} {Γ Γ' : Scope} {k : A → R} (hk : KSW G Γ k)
    (h : Scope.Sub Γ Γ') : KSW G Γ' k :=
  fun Γ'' h' t ht => hk Γ'' (h.trans h') t ht

theorem cutK_sw (G : Scope → A → Prop) (Γ : Scope) : KSW G Γ (cutK : A → R) :=
  fun _ _ _ _ => ScopeShape.cut

/-- Weakening a good term to a larger scope. -/
theorem GoodS.weaken {Γ Γ' : Scope} {t : R} (h : Scope.Sub Γ Γ') (ht : GoodS Γ t) :
    GoodS Γ' t :=
  ScopeShape.weaken GuardOK.mono h ht

theorem GoodS.fail {Γ : Scope} : GoodS Γ (NonDet.fail : R) := ScopeShape.fail

theorem GoodS.cut {Γ : Scope} : GoodS Γ (NonDet.cut : R) := ScopeShape.cut

theorem GoodS.choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → R} (hi : InScope Γ i)
    (h : ∀ k a, nth ars k = some a → GoodS ((i, a) :: Γ) (alts k)) :
    GoodS Γ (NonDet.choice i ars alts) := ScopeShape.choice hi h

theorem GoodS.guard {Γ : Scope} {g : ID} {c : Constraint} {x : R} (hc : GuardOK Γ c)
    (hx : GoodS Γ x) : GoodS Γ (NonDet.guard g c x) := ScopeShape.guard hc hx

/-- A fresh variable's ID comes from the supply, so it is in every scope. -/
theorem supply_inScope (Γ : Scope) (s : Supply) : InScope Γ s.id := trivial

/-- The body of `ensure · x` at any scoped result type. -/
theorem ensure.G_sw {x : R} {k : Bool.L → R} {Γ : Scope} {b : Bool.L}
    (hb : Bool.L.Good Γ b) : GoodS Γ x → KSW Bool.L.Good Γ k → GoodS Γ (ensure.G x k b) := by
  induction hb with
  | false => intro _ _; exact ScopeShape.fail
  | true => intro hx _; exact hx
  | choice hi _ ih =>
    intro hx hk
    exact ScopeShape.choice hi fun q a hq =>
      ih q a hq (hx.weaken (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _; exact ScopeShape.fail
  | hole hi =>
    intro _ hk
    exact Bool.L.narrow_sw hi fun _ t ht =>
      hk _ (Scope.Sub.choice _ _) t (Bool.L.good_iff.2 ht)
  | guard hc _ ih => intro hx hk; exact ScopeShape.guard hc (ih hx hk)
  | cut => intro _ _; exact ScopeShape.cut

theorem ensure.L_sw' : ∀ (n : Nat) {Γ : Scope} {b : Bool.L} {x : R}, Bool.L.Good Γ b →
    GoodS Γ x → GoodS Γ (ensure.L n b x)
  | 0, Γ, _, _, hb, hx => ensure.G_sw hb hx (cutK_sw _ Γ)
  | n + 1, _, _, _, hb, hx =>
    ensure.G_sw hb hx fun _ h _ ht => ensure.L_sw' n ht (hx.weaken h)

/-- **`&>`** at any scoped result type, at every fuel, in the walker's form (the condition
good in the generic sense too). -/
theorem ensure.L_sw (n : Nat) {Γ : Scope} {b : Bool.L} {x : R} (hb : GoodS Γ b)
    (hx : GoodS Γ x) : GoodS Γ (ensure.L n b x) :=
  ensure.L_sw' n (Bool.L.good_iff.2 hb) hx

end KicsLean
