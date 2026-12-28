{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R: the triples for many earlier blocks are asked for before CA31R's questions are used
-- up. Then the client can be behind CA31R's with the same solves: 16 and not 15.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA32R.ManyFirst where

open import Kics.Base
open import CA31E.Splits using (_⊒_)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls

accepted : fst (Run.before in-order no-zeros 31) ⊒ fst (Run.now-with in-order (zeros-of in-order) 31 if-gaining)
accepted = tt , tt

refused : fst (Run.before in-order no-zeros 31) ⊒ fst (Run.only-many in-order (zeros-of in-order) 31 if-gaining)
refused = tt , tt
