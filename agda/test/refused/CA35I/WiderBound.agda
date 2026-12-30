{-# OPTIONS --safe --cubical-compatible #-}

-- The text of b = 1, offered for b = 2. `CA35I.Controls.other-numbers` has the reply.
-- expect: UnequalTerms
-- because: "other query\n" != "there\nno text\n" of type
module CA35I.WiderBound where

open import Kics.Base
open import Asking using (_&_)
open import CA35I.Controls using (said; shown; after-one)

opened : said ("o l 90 - 2 4 1 " & shown after-one) ≡ "there\nno text\n"
opened = refl
