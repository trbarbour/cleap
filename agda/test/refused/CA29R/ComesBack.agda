{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R: something that is lost at 3 and known again at 4. The search from below isn't
-- the search one by one then, so the premise that what is lost stays lost can't be left out.
-- expect: UnequalTerms
-- because: never != CA28B.Search.from 3
module CA29R.ComesBack where

open import Kics.Base
open import CA28B.Search using (scan)
open import CA29R.Controls using (lost-from; comes-back)
open import CA29R.Search

accepted : double (lost-from 3) 8 ≡ scan (lost-from 3) 8
accepted = refl

wrong : double comes-back 8 ≡ scan comes-back 8
wrong = refl
