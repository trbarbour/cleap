{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA8, the separate proof: full Cubical, about the function that the plain
-- client runs. No module that runs imports it.
module SearchProof where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivFun)

import Kics.Bag as K
open import Kics.Base using (Nat)
open import Kics.Runtime using (Exhausted; status)
open import Meaning.Demand using (Val; _yields_)
open import Search.Certificate
open import Search.Positions using (Fin)
open import Search.Programs using (Query; type; tree)
open import Search.Sources using (source-of)
open import Search.UpTo using (certified)
open import Univalence.Enumeration
open import SearchPlain using (find; program)

certificate-of : (q : Query) (fuel : Nat) → Certificate {type q} (source-of q) (tree q) fuel (find q fuel)
certificate-of = certified

-- The client's obligation: the number of an entry is found again.
obligation : (q : Query) (fuel : Nat) (x : Exhausted (status (find q fuel))) (v : Val (type q)) (j : Fin (copies (certificate-of q fuel) v))
           → K.from (enumerateS (certificate-of q fuel) x v) (equivFun (transported (certificate-of q fuel) x v) j) ≡ j
obligation q fuel = recovers (certificate-of q fuel)

-- The whole program reduces on a closed request, in this mode too.
reduces : program "u 2 1" ≡ "cut 2\n"
reduces = refl
