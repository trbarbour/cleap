{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, the condition: the guard's sum asks for both of the numbers that are drawn.
-- It is read from the sum, which CA18B's reader finds in the generated source term. No
-- target, bound or tree is needed for it.
module CA20M.Asked where

open import Kics.Base
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_)
open import CA18B.Syntax using (Sum)
open import CA18B.Hints using (Item; unit; at; items)

-- What a variable of the guard stands for: one of the two draws, or a number that is given
data Role : Set where
  first second given : Role

-- One role for each number in scope
Roles : Ctx → Set
Roles ∅             = ⊤
Roles (Γ ▸ nat)     = Roles Γ × Role
Roles (Γ ▸ (_ ⊗ _)) = Roles Γ

role-of : {Γ : Ctx} → Var Γ nat → Roles Γ → Role
role-of here                  (_ , r) = r
role-of (there {σ = nat} x)   (ρ , _) = role-of x ρ
role-of (there {σ = _ ⊗ _} x) ρ       = role-of x ρ

is : Role → Role → Bool
is first  first  = true
is second second = true
is given  given  = true
is _      _      = false

or : Bool → Bool → Bool
or true  _ = true
or false b = b

and : Bool → Bool → Bool
and true  b = b
and false _ = false

module _ {Γ : Ctx} (ρ : Roles Γ) where

  asked : Role → List (Item Γ) → Bool
  asked r []          = false
  asked r (unit ∷ us) = asked r us
  asked r (at x ∷ us) = or (is r (role-of x ρ)) (asked r us)

  asks-both : Sum Γ → Bool
  asks-both g = and (asked first (items g)) (asked second (items g))
