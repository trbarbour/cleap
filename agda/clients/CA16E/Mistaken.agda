{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: well-typed renamings with a mistake at a binder. Each differs from the
-- reference in `lift` alone. In a context of numbers every place has the same type, so
-- no type stops them. Which law does each break, and which of the forms shows it?
module CA16E.Mistaken where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; cong)
open import Meaning.Demand
open import Meaning.Answers using (⟦_⟧)
open import CA13F.Spec using (Three)
import CA13F.Spec as Spec
open import CA16E.Rename
open import CA16E.Expected using (module Straight; module Turned)
open import CA16E.Interpret using (Apart; pull; moved; mapᴸ)
open import CA16E.Agree
open import CA16E.Tests

------------------------------------------------------------------------
-- The reference with its `lift` as a parameter

Lift : Set
Lift = ∀ {Γ Δ σ} → Ren Γ Δ → Ren (Γ ▸ σ) (Δ ▸ σ)

renameBy  : Lift → ∀ {Γ Δ τ} → Ren Γ Δ → Exp Γ τ → Exp Δ τ
renameBy* : Lift → ∀ {Γ Δ Φ} → Ren Γ Δ → Args Γ Φ → Args Δ Φ
renameBy l r (var x)     = var (r x)
renameBy l r zeroᵉ       = zeroᵉ
renameBy l r (sucᵉ e)    = sucᵉ (renameBy l r e)
renameBy l r (pairᵉ a b) = pairᵉ (renameBy l r a) (renameBy l r b)
renameBy l r (a ⁇ᵉ b)    = renameBy l r a ⁇ᵉ renameBy l r b
renameBy l r failᵉ       = failᵉ
renameBy l r (bindᵉ e b) = bindᵉ (renameBy l r e) (renameBy l (l r) b)
renameBy l r (call f as) = call f (renameBy* l r as)
renameBy l r (rec e z s) = rec (renameBy l r e) (renameBy l r z) (renameBy l (l (l r)) s)
renameBy* l r ε        = ε
renameBy* l r (as ▹ a) = renameBy* l r as ▹ renameBy l r a

------------------------------------------------------------------------
-- Variables by their number, 0 the newest

place : ∀ {Γ τ} → Var Γ τ → Nat
place here      = zero
place (there x) = suc (place x)

private
  same-type : (σ τ : Ty) → Maybe (σ ≡ τ)
  same-type nat     nat     = just refl
  same-type nat     (_ ⊗ _) = nothing
  same-type (_ ⊗ _) nat     = nothing
  same-type (σ ⊗ σ′) (τ ⊗ τ′) with same-type σ τ | same-type σ′ τ′
  ... | just refl | just refl = just refl
  ... | _         | _         = nothing

  -- The variable at a place, if there is one and it has this type
  at : (Γ : Ctx) → Nat → (τ : Ty) → Maybe (Var Γ τ)
  at ∅       n       τ = nothing
  at (Γ ▸ σ) zero    τ with same-type σ τ
  ... | just refl = just here
  ... | nothing   = nothing
  at (Γ ▸ σ) (suc n) τ with at Γ n τ
  ... | just x  = just (there x)
  ... | nothing = nothing

  or : {A : Set} → Maybe A → A → A
  or (just a) _ = a
  or nothing  b = b

  size : Ctx → Nat
  size ∅       = zero
  size (Γ ▸ _) = suc (size Γ)

  _≥_ : Nat → Nat → Bool
  m     ≥ zero  = true
  zero  ≥ suc n = false
  suc m ≥ suc n = m ≥ n

-- Where no variable of the right type is at the mistaken place, these do what is right.

-- The bound variable is kept. An older one is renamed, but keeps the place that it has
-- outside the binder.
unlifted : Lift
unlifted {Γ} {Δ} {σ} r x with front x
... | inl refl = here
... | inr y    = or (at (Δ ▸ σ) (place (r y)) _) (there (r y))

-- The bound variable is kept. An older one is looked up by its place inside the binder.
unlowered : Lift
unlowered {Γ} {Δ} {σ} r {τ} x with front x
... | inl refl = here
... | inr y with at Γ (place x) τ
...   | just z  = or (at (Δ ▸ σ) (place (r z)) τ) (there (r y))
...   | nothing = or (at (Δ ▸ σ) (place x) τ) (there (r y))

-- The binder isn't noticed: every place is renamed as it would be outside.
unbound : Lift
unbound {Γ} {Δ} {σ} r {τ} x with at Γ (place x) τ
... | just z  = or (at (Δ ▸ σ) (place (r z)) τ) (lift r x)
... | nothing = or (at (Δ ▸ σ) (place x) τ) (lift r x)

-- Right under two binders and `unlifted` from the third one on
third : Lift
third {Γ} r x = if size Γ ≥ 5 then unlifted r x else lift r x
  where
  if_then_else_ : {A : Set} → Bool → A → A → A
  if true  then a else b = a
  if false then a else b = b

------------------------------------------------------------------------
-- The laws, for the rotation and one binder: what happens to the four places

Four : Ctx
Four = Three ▸ nat

private
  places : ∀ {Δ} → Ren Four Δ → List Nat
  places r = place (r {nat} here) ∷ place (r {nat} (there here)) ∷ place (r {nat} (there (there here))) ∷ place (r {nat} (there (there (there here)))) ∷ []

  to′ from′ : Ren Three Three
  to′   = to turn
  from′ = from turn

-- Outside, 0 goes to 2, 1 to 0 and 2 to 1. So under a binder:
_ : places (lift to′) ≡ 0 ∷ 3 ∷ 1 ∷ 2 ∷ []
_ = refl
_ : places (unlifted to′) ≡ 0 ∷ 2 ∷ 0 ∷ 1 ∷ []
_ = refl
_ : places (unlowered to′) ≡ 0 ∷ 0 ∷ 1 ∷ 3 ∷ []
_ = refl
_ : places (unbound to′) ≡ 2 ∷ 0 ∷ 1 ∷ 3 ∷ []
_ = refl

-- Identity: `unlifted` breaks it, and the two others keep it.
_ : places (unlifted (idʳ {Three})) ≡ 0 ∷ 0 ∷ 1 ∷ 2 ∷ []
_ = refl
_ : places (unlowered (idʳ {Three})) ≡ places (idʳ {Four})
_ = refl
_ : places (unbound (idʳ {Three})) ≡ places (idʳ {Four})
_ = refl

-- Composition, here of the rotation with its inverse and with itself: `unlowered` breaks it.
_ : places (unlowered from′ ∘ʳ unlowered to′) ≡ 0 ∷ 0 ∷ 2 ∷ 3 ∷ []
_ = refl
-- `unbound` keeps this one too. So identity and composition don't make a renaming right.
unbound-inverse : places (unbound from′ ∘ʳ unbound to′) ≡ places (unbound (from′ ∘ʳ to′))
unbound-inverse = refl
unbound-twice : places (unbound to′ ∘ʳ unbound to′) ≡ places (unbound (to′ ∘ʳ to′))
unbound-twice = refl

-- What it breaks is the law for a term that moves under a binder: 1, which is the newest
-- outside, must go where 0 goes outside, one place further away.
unbound-moves : place (unbound {σ = nat} to′ {nat} (there here)) ≡ suc (place (to′ {nat} here)) → ⊥
unbound-moves ()

------------------------------------------------------------------------
-- Which forms show a mistake. `shown` compares the mistaken term with the reference one, by
-- syntax and by the first values c, t, b, smallest sum first, for which the answers differ.

data Shown : Set where
  same-term      : Shown
  only-in-syntax : Shown                       -- the same answers for every sum below 5
  at-values      : Nat × Nat × Nat → Shown

shown : Exp Three (nat ⊗ nat) → Exp Three (nat ⊗ nat) → Shown
shown e f with same-code (code e) (code f) | first-values e f 5
... | true  | _       = same-term
... | false | nothing = only-in-syntax
... | false | just v  = at-values v

six ten : List (Exp Three (nat ⊗ nat))
six = Spec.ignoring ∷ Spec.asking ∷ Spec.unread ∷ Spec.drawn ∷ Spec.renamed ∷ Spec.inside ∷ []
ten = Spec.ignoring ∷ Spec.asking ∷ Spec.unread ∷ Spec.drawn ∷ Spec.renamed ∷ Spec.inside ∷
      Straight.deep ∷ Straight.oneDraw ∷ Straight.twoDraws ∷ Straight.passed ∷ []

Wrong : Set
Wrong = Exp Three (nat ⊗ nat) → Exp Three (nat ⊗ nat)

against : Wrong → List Shown
against wrong = go ten
  where
  go : List (Exp Three (nat ⊗ nat)) → List Shown
  go []       = []
  go (e ∷ es) = shown (wrong e) (turned e) ∷ go es

-- At these values, does every form show this mistake that shows it at all?
notices : Wrong → List (Exp Three (nat ⊗ nat)) → Values → Bool
notices wrong []       v           = true
notices wrong (e ∷ es) (k , m , n) with same-answers (answers (wrong e) k m n) (answers (turned e) k m n) | shown (wrong e) (turned e)
... | true | at-values _ = false
... | _    | _           = notices wrong es (k , m , n)

mistakes : List Wrong
mistakes = renameBy unlifted to′ ∷ renameBy unlowered to′ ∷ renameBy unbound to′ ∷ renameBy third to′ ∷ rename from′ ∷ []

-- c, t, b: all mistakes at once
all-noticed : List (Exp Three (nat ⊗ nat)) → Values → Bool
all-noticed es v = go mistakes
  where
  go : List Wrong → Bool
  go []       = true
  go (w ∷ ws) = notices w es v && go ws

-- The columns: ignoring, asking, unread, drawn, renamed, inside, deep, oneDraw, twoDraws, passed
-- The older variables left where they were outside: every form shows it.
unlifted-shown : against (renameBy unlifted to′) ≡
  at-values (0 , 0 , 0) ∷ at-values (0 , 0 , 0) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 1 , 0) ∷ at-values (0 , 1 , 0) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ []
unlifted-shown = refl
unlowered-shown : against (renameBy unlowered to′) ≡
  at-values (0 , 0 , 0) ∷ only-in-syntax ∷ at-values (0 , 1 , 0) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 1 , 0) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 1 , 0) ∷ at-values (0 , 1 , 0) ∷ []
unlowered-shown = refl
unbound-shown : against (renameBy unbound to′) ≡
  at-values (0 , 0 , 1) ∷ only-in-syntax ∷ at-values (0 , 0 , 0) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 1 , 0) ∷ at-values (0 , 1 , 0) ∷ []
unbound-shown = refl
-- None of the six has a third binder, so none of them shows this.
third-shown : against (renameBy third to′) ≡
  same-term ∷ same-term ∷ same-term ∷ same-term ∷ same-term ∷ same-term ∷ at-values (0 , 0 , 1) ∷ same-term ∷ same-term ∷ same-term ∷ []
third-shown = refl
-- The reference itself, but in the other direction
backwards-shown : against (rename from′) ≡
  at-values (0 , 0 , 1) ∷ only-in-syntax ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ at-values (0 , 0 , 1) ∷ []
backwards-shown = refl

-- One question is enough: with c = 1, t = 0 and b = 2 each form shows every mistake that it
-- shows at all, and no two of the ten have the same answers. No smaller sum does both.
-- `asking` is the weak one. It returns nothing, whatever the values are, so three of the
-- mistakes in it are seen in its syntax only.
suits : List (Exp Three (nat ⊗ nat)) → Values → Bool
suits es (c , t , b) = all-noticed es (c , t , b) && all-apart es (t , b , c)

enough : first-with (suits six) 7 ≡ just (1 , 0 , 2)
enough = refl
enough-for-ten : first-with (suits ten) 7 ≡ just (1 , 0 , 2)
enough-for-ten = refl

-- To tell the six from each other a smaller one would do, t = 0, b = 1 and c = 1. But with
-- b = c the two bounds may be exchanged unseen.
smallest-apart : first-with (all-apart six) 7 ≡ just (0 , 1 , 1)
smallest-apart = refl

------------------------------------------------------------------------
-- A renaming that sends two variables to one isn't covered by `Interpret.renamed`, and must
-- not be. The answers stay, but the one variable is demanded where only one of the two was.

Two : Ctx
Two = ∅ ▸ nat ▸ nat

merged : Ren Two (∅ ▸ nat)
merged = cases (λ {τ} _ → Var (∅ ▸ nat) τ) here (cases (λ {τ} _ → Var (∅ ▸ nat) τ) here λ ())

not-apart : Apart merged → ⊥
not-apart a = a {nat} {nat} here (there here) tt

merged-demands : mapᴸ (moved merged) (⟦ rename merged (var here) ⟧ (tt , zeroᵖ)) ≡ ⟦ var here ⟧ (pull merged (tt , zeroᵖ)) → ⊥
merged-demands ()
