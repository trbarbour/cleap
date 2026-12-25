{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, the guard as syntax. `guard-of` looks through a GENERATED source term for a
-- guard `settled (minus t g) p` and reads `g` as a sum of variables and units. `run` is
-- the lifted program of such a sum, at the places in the supply that the generator uses.
module CA18B.Syntax where

open import Kics.Base
open import Kics.Runtime using (Supply; Tree; left; right)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_; +ᴱ)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minusᴸ; minusᴱ; settledᴸ; settledᴱ)

infixl 6 _⊕_
data Sum (Γ : Ctx) : Set where
  nil : Sum Γ
  up  : Sum Γ → Sum Γ
  at  : Var Γ nat → Sum Γ
  _⊕_ : Sum Γ → Sum Γ → Sum Γ

term : {Γ : Ctx} → Sum Γ → Exp Γ nat
term nil     = zeroᵉ
term (up g)  = sucᵉ (term g)
term (at x)  = var x
term (g ⊕ h) = call +ᴱ (ε ▹ term g ▹ term h)

run : {Γ : Ctx} → Sum Γ → Supply → Envᴸ Γ → Natᴸ
run nil     s γ = zeroᴸ
run (up g)  s γ = sucᴸ (run g (left s) γ)
run (at x)  s γ = valueᴸ x γ
run (g ⊕ h) s γ = (left s +ᴸ run g (left (right s)) γ) (run h (left (right (right s))) γ)

-- The guard as the generator lifts it: `p`, if `t` is the sum
guarded : {Γ : Ctx} → Sum Γ → Supply → Nat → Envᴸ Γ → Pairᴸ → Tree (Nat × Nat)
guarded g s t γ p = observePair (settledᴸ (left s) (minusᴸ (left (left (right s))) (numᴸ t) (run g (left (right (right (left (right s))))) γ)) p)

------------------------------------------------------------------------
-- Are two terms the same? Only used to recognise a callee. No proof rests on the answer.

private
  same-var : {Γ Δ : Ctx} {σ τ : Ty} → Var Γ σ → Var Δ τ → Bool
  same-var here      here      = true
  same-var (there x) (there y) = same-var x y
  same-var _         _         = false

same-term : {Γ Δ : Ctx} {σ τ : Ty} → Exp Γ σ → Exp Δ τ → Bool
same-args : {Γ Δ Φ Ψ : Ctx} → Args Γ Φ → Args Δ Ψ → Bool
same-term (var x)     (var y)     = same-var x y
same-term zeroᵉ       zeroᵉ       = true
same-term (sucᵉ a)    (sucᵉ b)    = same-term a b
same-term (pairᵉ a b) (pairᵉ c d) = same-term a c && same-term b d
same-term (a ⁇ᵉ b)    (c ⁇ᵉ d)    = same-term a c && same-term b d
same-term failᵉ       failᵉ       = true
same-term (bindᵉ a b) (bindᵉ c d) = same-term a c && same-term b d
same-term (call f as) (call g bs) = same-term f g && same-args as bs
same-term (rec a b c) (rec d e f) = same-term a d && (same-term b e && same-term c f)
same-term _           _           = false
same-args ε        ε        = true
same-args (as ▹ a) (bs ▹ b) = same-args as bs && same-term a b
same-args _        _        = false

------------------------------------------------------------------------
-- The readers

private
  if : {A : Set} → Bool → Maybe A → Maybe A
  if true  m = m
  if false m = nothing

  one : {A B : Set} → (A → B) → Maybe A → Maybe B
  one f nothing  = nothing
  one f (just a) = just (f a)

  two : {A B C : Set} → (A → B → C) → Maybe A → Maybe B → Maybe C
  two f (just a) (just b) = just (f a b)
  two f _        _        = nothing

  -- A variable of a number
  number : {Γ : Ctx} (τ : Ty) → Var Γ τ → Maybe (Var Γ nat)
  number nat     x = just x
  number (_ ⊗ _) x = nothing

-- A term with a choice, a failure, a match, or a call of anything but `+` isn't a sum.
sum-of : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Maybe (Sum Γ)
sum-of (var {τ = τ} x)         = one at (number τ x)
sum-of zeroᵉ                   = just nil
sum-of (sucᵉ a)                = one up (sum-of a)
sum-of (call f (ε ▹ a ▹ b))    = if (same-term f +ᴱ) (two _⊕_ (sum-of a) (sum-of b))
sum-of _                       = nothing

-- A guard, in the context of the bindings around it
record Guard : Set where
  constructor guard
  field
    scope : Ctx
    owed  : Var scope nat
    sum   : Sum scope

-- Through bindings, down to the first call of `settled` on a `minus`
guard-of : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Maybe Guard
minus-of : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Maybe Guard
guard-of (bindᵉ _ b)          = guard-of b
guard-of (call f (ε ▹ a ▹ _)) = if (same-term f settledᴱ) (minus-of a)
guard-of _                    = nothing
minus-of {Γ} (call f (ε ▹ var {τ = τ} t ▹ a)) = if (same-term f minusᴱ) (two (guard Γ) (number τ t) (sum-of a))
minus-of _ = nothing

-- The term of a guard again, with what stands behind it
guard-term : (g : Guard) → Exp (Guard.scope g) (nat ⊗ nat) → Exp (Guard.scope g) (nat ⊗ nat)
guard-term (guard _ t g) p = call settledᴱ (ε ▹ call minusᴱ (ε ▹ var t ▹ term g) ▹ p)
