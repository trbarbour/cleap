{-# OPTIONS --safe --cubical-compatible #-}

-- A mark must also close a key that is requested twice. If it only says that the key wasn't decided before, the second y divides the paths again. Without the second y, both marks agree.
-- expect: UnequalTerms
-- because: by-undecided 3 (y , x , y , tt) 1 [] (tree again) 0
module CA28H.OpenTwice where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; again)
open import CA28H.Factors
open import CA28H.Controls

accepted : by-undecided 2 (y , x , tt) 1 [] (tree again) 1 ≡ chosen scanned indexed 2 (y , x , tt) 1 [] (tree again) 1
accepted = refl

refused : by-undecided 3 (y , x , y , tt) 1 [] (tree again) 0 ≡ chosen scanned indexed 3 (y , x , y , tt) 1 [] (tree again) 0
refused = refl
