{-# OPTIONS --safe --cubical-compatible #-}

-- The text of 4 4 2, offered for 5 4 2. `CA34I.Controls.another-query` has the reply.
-- expect: UnequalTerms
-- because: "other query\n" != "there\nno text\n" of type
module CA34I.OtherQuery where

open import Kics.Base
open import CA22M.Client using (allow)
open import CA34I.Connector using (fill)
open import CA34I.Controls using (again; text)

opened : again (fill 5 4 2) text (allow 30 ∷ []) ≡ "there\nno text\n"
opened = refl
