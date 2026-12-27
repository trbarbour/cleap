{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q: a chain's evidence for a number that is computed from an earlier draw.
-- expect: UnequalTerms
-- because: weighᴸ
module CA30Q.NoEvidence where

open import Kics.Base
open import CA19F.Certified using (a-numeral; an-upTo; Chain-offer)
open import CA19F.Queries using (change-offer; weighed-offer)
open import CA28O.Chains using (change-args)
open import CA29S.Weighed using (weighed-args)

accepted : Chain-offer change-offer [] (change-args 9 2 1)
accepted = an-upTo _ 2 refl , an-upTo _ 1 refl , tt

refused : Chain-offer weighed-offer [] (weighed-args 2 9)
refused = an-upTo _ 2 refl , an-upTo _ 2 refl , tt
