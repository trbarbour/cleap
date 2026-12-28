{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D: three blocks each share one tuple with the last one, always a different one. The
-- number is 5. If CA31D's discount and the new one are both taken off, the same tuples are taken
-- off twice, and the limit is 1.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA32D.Added where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA32D.Controls using (outside ; all-known ; uppers ; added)

accepted : 5 ≤ fst (snd (uppers outside (all-known outside)))
accepted = tt

refused : 5 ≤ added outside (all-known outside)
refused = tt
