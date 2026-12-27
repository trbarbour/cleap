{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30O: the first page has 3 rows where 4 were asked for. The next page starts with the
-- number that the first one returned, and not with 0 + 4.
-- expect: UnequalTerms
-- because: not-next != joined-as
module CA30O.StartAfterLength where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA30O.Join

first longer : Page
first = page (asks 0 4 4 2 5 0 4) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut
longer = page (asks 0 4 4 2 5 0 6) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut

accepted : join first (page (asks 0 4 4 2 5 3 2) [] 3 false cut) ≡ joined-as longer
accepted = refl

wrong : join first (page (asks 0 4 4 2 5 4 2) [] 4 false cut) ≡ joined-as longer
wrong = refl
