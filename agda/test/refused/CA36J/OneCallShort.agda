{-# OPTIONS --safe --cubical-compatible #-}

-- The third process has to make 20 transitions again, and is allowed 19. `CA36J.Controls.one-short` has the reply.
-- expect: UnequalTerms
-- because: "missing 1\nno text\n" !=
module CA36J.OneCallShort where

open import Kics.Base
open import Asking using (_&_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA36J.Controls using (said; go; at; as-text)

opaque
  unfolding more-counted from-list

  arrived : said (go (at 20) " a19") ≡ "there\n" & as-text (at 20) & "\n"
  arrived = refl
