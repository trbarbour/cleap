{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, the earliest boundary: the two queries as the host elaborated them, beside
-- clauses written by hand. No reader of declarations has seen them yet, so a difference
-- here is a mistake in the declaration or in its reading by a person, and never one of
-- `expandBinds`. What comes after this point is compared in Reified and Lifted.
module CA13F.Elaborated where

open import Kics.Base
open import Kics.Source using (share; fresh)
open import Kics.Types using (Pair; pair)
open import Kics.Examples using (upTo)
open import Agda.Builtin.Reflection
open import Agda.Builtin.String using (String)
open import CA11H.Workload using (change; redrawn; minus; settled)
open import CA13F.Look

private
  given implied : {A : Set} → A → Arg A
  given   = arg (arg-info visible (modality relevant quantity-ω))
  implied = arg (arg-info hidden (modality relevant quantity-ω))

  Number Two : Term
  Number = def (quote Nat) []
  Two    = def (quote Pair) []

  -- `bind label ⇐ e inn body`, whose result is a pair
  bound : String → Term → Term → Term
  bound label e body = def (quote share) (implied Number ∷ implied Two ∷ given e ∷ given (lam visible (abs label body)) ∷ [])

  counted : Term → Term
  counted m = def (quote upTo) (given m ∷ [])

  infixl 6 _⊕_
  _⊕_ : Term → Term → Term
  m ⊕ n = def (quote _+_) (given m ∷ given n ∷ [])

  -- Within both draws: how many binders stand between a use and its origin.
  y x c b t : Term
  y = var 0 []
  x = var 1 []
  c = var 2 []
  b = var 3 []
  t = var 4 []

  query : Term → Definition
  query paid = function
    (clause (("t" , given Number) ∷ ("b" , given Number) ∷ ("c" , given Number) ∷ [])
            (given (var 2) ∷ given (var 1) ∷ given (var 0) ∷ [])
            (bound "x" (counted (var 1 [])) (bound "y" (counted (var 1 []))
              (def (quote settled) (given (def (quote minus) (given t ∷ given paid ∷ [])) ∷
                                    given (con (quote pair) (given x ∷ given y ∷ [])) ∷ []))))
     ∷ [])

change-written : definitionOf change ≡ query (x ⊕ (y ⊕ y))
change-written = refl

redrawn-written : definitionOf redrawn ≡ query (def (quote fresh) (implied Number ∷ given (counted b) ∷ []) ⊕ (y ⊕ y))
redrawn-written = refl
