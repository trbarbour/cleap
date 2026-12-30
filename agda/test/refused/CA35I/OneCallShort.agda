{-# OPTIONS --safe --cubical-compatible #-}

-- A text of 20 transitions, and 19 are made again. `CA35I.Controls.one-short` has the reply.
-- expect: UnequalTerms
-- because: "missing 1\nno text\n" !=
module CA35I.OneCallShort where

open import Kics.Base
open import Asking using (_&_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA35I.Controls using (said; shown; after-one)

opaque
  unfolding more-counted from-list

  arrived : said ("o l 90 - 1 4 1 " & shown after-one & " a19") ≡ "there\n" & shown after-one & "\n"
  arrived = refl
