{-# OPTIONS --safe --cubical-compatible #-}

-- A text of 30 transitions, and only 20 are made again. `CA34I.Controls.too-few` has the reply.
-- expect: UnequalTerms
-- because: "missing 10\nno text\n" != "there\n" of type
module CA34I.TooFewCalls where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA22M.Client using (allow)
open import CA34I.Connector using (fill)
open import CA34I.Controls using (again; text)

opaque
  unfolding more-counted from-list

  arrived : again (fill 4 4 2) text (allow 20 ∷ []) ≡ "there\n"
  arrived = refl
