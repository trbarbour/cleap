{-# OPTIONS --safe --cubical-compatible #-}

-- A text sealed with the sum first, and a program that writes z first. `CA36I.Controls.swapped-refused` has the reply.
-- expect: UnequalTerms
-- because: "other layout: sum first\n" != "there\nno text\n"
module CA36I.SwappedPage where

open import Kics.Base
open import Asking using (_&_)
open import CA36I.Envelope
open import CA36I.Controls using (says; policy-of; plain; other; after-one; as-text)

opened : says (policy-of other refuse-other refuse-untagged) ("o l 90 - 1 4 1 " & as-text (seal plain after-one)) ≡ "there\nno text\n"
opened = refl
