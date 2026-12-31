{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K: the theorem on the upper limit needs a choice that doesn't depend on the triples.
-- expect: UnequalTerms
-- because: (all-earlier over as) != (CA32D.Many.gaining over [] as) of type
module CA36K.NotSteady where

open import Kics.Base
open import CA31E.Splits using (_⊒_)
open import CA32D.Many using (if-gaining ; all-earlier)
open import CA32R.Combined using (many-bounds)
open import CA36K.Controls
open import CA36K.Inside

accepted : many-bounds all-earlier sizes its-own ⊒ many-bounds all-earlier sizes one-more
accepted = INSIDE all-earlier all-is-steady sizes its-own one-more tells-more

refused : many-bounds if-gaining sizes its-own ⊒ many-bounds if-gaining sizes one-more
refused = INSIDE if-gaining all-is-steady sizes its-own one-more tells-more
