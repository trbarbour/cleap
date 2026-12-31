{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L: another count for a triple that has an entry is not written, whatever the order of its members.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA36L.OverwrittenCount where

open import Kics.Base
open import CA36L.Controls
open import CA36L.Import using (write)

accepted : how-many (shown-now (write with-one (b₂ , b₀ , b₃) 2)) ≡ 1
accepted = refl

refused : how-many (shown-now (write with-one (b₂ , b₀ , b₃) 3)) ≡ 1
refused = refl
