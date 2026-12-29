{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A, what reflection settles. The macros take the declaration's name, compute its
-- source term again from its clauses and compare. So the term below is that of the
-- declaration and of no other. That the term MEANS what a reader sees in the declaration is
-- no theorem: Agda has no meaning for `upTo` with choices, and the reifier is trusted there.
-- This term is written by hand from the guide's text, as a check of the reifier.
module CA33A.Reflected where

open import Kics.Base
open import Kics.Examples using (upToᴱ; +ᴱ)
open import Meaning.Demand
open import CA11H.Workload using (minusᴱ; settledᴱ)
open import CA12H.Entries using (sourceOf; programOf)
open import CA31A.Stock using (joined; joinedᴸ; R-joined)

-- joined t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + ((y + (y + y)) + y))) (pair x y))
by-hand : Exp (∅ ▸ nat ▸ nat ▸ nat) (nat ⊗ nat)
by-hand = bindᵉ (call upToᴱ (ε ▹ var (there here)))
          (bindᵉ (call upToᴱ (ε ▹ var (there here)))
          (call settledᴱ (ε ▹ call minusᴱ (ε ▹ t ▹ (x ⊕ ((y ⊕ (y ⊕ y)) ⊕ y))) ▹ pairᵉ x y)))
  where
  Γ : Ctx
  Γ = ∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat
  t x y : Exp Γ nat
  t = var (there (there (there (there here))))
  x = var (there here)
  y = var here
  _⊕_ : Exp Γ nat → Exp Γ nat → Exp Γ nat
  a ⊕ b = call +ᴱ (ε ▹ a ▹ b)

declared : sourceOf R-joined joined ≡ by-hand
declared = refl

run : programOf R-joined joined ≡ joinedᴸ
run = refl
