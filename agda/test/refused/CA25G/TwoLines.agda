{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G: block 0 is priced once on one line of sessions, and twice if the status is
-- asked of the same old session twice.
-- expect: UnequalTerms
-- because: 2 != 1
module CA25G.TwoLines where

open import Kics.Base
open import CA24I.Session using (the-status)
open import CA25G.Marked
open import CA25G.Right using (occurs)
open import CA25G.Controls using (start ; twice-asked)

accepted : occurs 0 (all-notes (run 2 [] (the-status ∷ the-status ∷ []) start)) ≡ 1
accepted = refl

wrong : occurs 0 twice-asked ≡ 1
wrong = refl
