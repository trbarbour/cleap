{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- A client that runs the operation and uses its theorem, through one interface.
-- Each answer comes with two obligations of the client's own, which it discharges
-- with imported theorems. They are erased, and so is every use of univalence.
module WithEvidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Equality using (eqToPath)
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)

open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import Univalence.Verified
open import Reading

record Converted (ss : List Side) : Set₁ where
  constructor converted
  field
    codes          : List Code
    @0 transported : transport (λ i → List (ua (asEquiv straight) i)) ss ≡ codes
    @0 same-picks  : {B : Set} (l r : B) → map (λ c → pickCode c l r) codes ≡ map (λ s → pickSide s l r) ss
open Converted public

module S = Verified straight-verified
module X = Verified crossed-verified

convertAll : (ss : List Side) → Converted ss
convertAll ss = converted (map S.convert ss) (moves ss) (picks ss)
  where
  @0 moves : ∀ ss → transport (λ i → List (ua (asEquiv straight) i)) ss ≡ map S.convert ss
  moves []       = refl
  moves (s ∷ ss) = cong₂ _∷_ (S.is-transport s) (moves ss)
  @0 picks : ∀ ss {B : Set} (l r : B) → map (λ c → pickCode c l r) (map S.convert ss) ≡ map (λ s → pickSide s l r) ss
  picks []       l r = refl
  picks (s ∷ ss) l r = cong₂ _∷_ (eqToPath (straight-keeps s l r)) (picks ss l r)

-- Which explicit map runs is decided by the input. That needs no path.
conversion : Route → List Side → List Code
conversion by-straight ss = codes (convertAll ss)
conversion by-crossed  ss = map X.convert ss

program : String → String
program = run conversion
