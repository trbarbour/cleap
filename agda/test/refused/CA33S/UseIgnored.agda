{-# OPTIONS --safe --cubical-compatible #-}

-- Session 1 asked for a clear and then used the index. Its three places stay when the other session asks. If the use doesn't end the wish, they go.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA33S.UseIgnored where

open import Kics.Base
open import CA33S.Controls using (ask-by-other ; asked-once ; used-since)
open import CA33S.Wished using (Heeding)

accepted : ask-by-other (Heeding.wishes (fst used-since)) ≡ 3
accepted = refl

refused : ask-by-other (Heeding.wishes (fst asked-once)) ≡ 3
refused = refl
