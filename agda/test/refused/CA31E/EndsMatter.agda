{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E: with a checkpoint wherever a part ends, one part of two solves tells less than two
-- parts of one. So this can't be the rule of a client whose parts don't matter.
-- expect: UnequalTerms
-- because: 1 != 2
module CA31E.EndsMatter where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA31E.Controls

accepted : after every-solve (2 ∷ []) a-b-a ≡ (from-to 1 3 , 0) ∷ (from-to 2 2 , 0) ∷ []
accepted = refl

wrong : AtTheEnds.ends a-b-a (2 ∷ []) (Of.start a-b-a between-rounds) (from-to 1 3) ≡ AtTheEnds.ends a-b-a (1 ∷ 1 ∷ []) (Of.start a-b-a between-rounds) (from-to 1 3)
wrong = refl
