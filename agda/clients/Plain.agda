{-# OPTIONS --safe --cubical-compatible #-}

-- A client of the core alone. It runs the operation, and can use the laws that
-- the core states with builtin equality. It can't import a univalent module
-- (test/refused/PlainImportsProof.agda), so it can't even state the others.
module Plain where

open import Kics.Base
open import Interface.Choice
open import Reading
open import Agda.Builtin.String using (String)

convertAll : Route → List Side → List Code
convertAll by-straight = map straightTo
convertAll by-crossed  = map crossedTo

returnAll : Route → List Code → List Side
returnAll by-straight = map straightFrom
returnAll by-crossed  = map crossedFrom

program : String → String
program = run convertAll returnAll

-- An obligation of the client's own, discharged with the core's branch law.
same-picks : {B : Set} (l r : B) (ss : List Side)
           → map (λ c → pickCode c l r) (convertAll by-straight ss) ≡ map (λ s → pickSide s l r) ss
same-picks l r []       = refl
same-picks l r (s ∷ ss) rewrite straight-keeps s l r | same-picks l r ss = refl
