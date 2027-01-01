{-# OPTIONS --safe --cubical-compatible #-}

-- After three of four lines the state is that of 20, and not that of the whole command.
-- `CA38I.Controls.its-text` has 20.
-- expect: UnequalTerms
-- because: CA22B.Text.Symbol.d2 != CA22B.Text.Symbol.d4 of type
module CA38I.TextOfTheWhole where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA37J.Owner using (holding)
open import CA37T.Owner using (the-old)
open import CA38I.Through using (shorter)
open import CA38I.Controls using (at; text; commanded; pages-wanted; from-10)

opaque
  unfolding more-counted more-countedᶜ from-list

  its-text : text from-10 the-old (shorter 3 from-10 (commanded nothing pages-wanted)) ≡ just (at 40)
  its-text = refl
