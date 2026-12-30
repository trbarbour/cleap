{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36E: the same singleton five times. Its union has one tuple, but singles, pairs, triples and fours can't tell it.
-- expect: UnequalTerms
-- because: nothing != just 1 of type Maybe Nat
module CA36E.FivePoints where

open import Kics.Base
open import CA36E.Controls using (in-full ; number₅ ; four-points ; five-points)

neighbour : number₅ (fst (in-full four-points)) ≡ just 1
neighbour = refl

refused : number₅ (fst (in-full five-points)) ≡ just 1
refused = refl
