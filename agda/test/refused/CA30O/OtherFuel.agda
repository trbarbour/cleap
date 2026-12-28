{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30O: the second page was made with fuel 4 in place of 5. It is empty, and the page for
-- fuel 5 has the same rows, next number and flags. It isn't put behind the first one.
-- expect: UnequalTerms
-- because: other-query != joined-as
module CA30O.OtherFuel where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA30O.Join

first longer : Page
first = page (asks 0 4 4 2 5 0 3) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut
longer = page (asks 0 4 4 2 5 0 5) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut

accepted : join first (page (asks 0 4 4 2 5 3 2) [] 3 false cut) ≡ joined-as longer
accepted = refl

wrong : join first (page (asks 0 4 4 2 4 3 2) [] 3 false cut) ≡ joined-as longer
wrong = refl
