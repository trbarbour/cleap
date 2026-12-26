{-# OPTIONS --safe --cubical-compatible #-}

-- A block that is started again asks for all its units again.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA20D.Replayed where

open import Kics.Base
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20D.Account
open import CA20D.Controls

accepted : status (told-by (resume-all 1 (from-start 2 inside))) ≡ exhausted
accepted = refl

refused : status (told-by (replayed 1 (wait (held [] [] (part 3 (a , b , c , tt) [] number 0))))) ≡ exhausted
refused = refl
