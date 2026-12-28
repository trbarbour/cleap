{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31F: two blocks with the same number of tuples needn't lie in each other. After their pair
-- is solved, the test says so.
-- expect: UnequalTerms
-- because: false != true
module CA31F.SameSize where

open import Kics.Base
open import CA31F.Controls
open import CA31F.Sweep using (lies-in ; no-sweep)

accepted : lies-in (numbers-of sizes) (solved-with no-sweep sizes ((a , c) ∷ [])) a c ≡ true
accepted = refl

wrong : lies-in (numbers-of sizes) (solved-with no-sweep sizes ((a , b) ∷ [])) a b ≡ true
wrong = refl
