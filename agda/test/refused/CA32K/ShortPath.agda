{-# OPTIONS --safe --cubical-compatible #-}

-- With at most two steps, the names 3 and 7 have one place, and 3 finds the session of 7.
-- expect: UnequalTerms
-- because: 7 != 3 of type Nat
module CA32K.ShortPath where

open import Kics.Base
open import CA32K.Controls using (short-path)
open import CA32K.Named

accepted : find (put (path 7) 7 (put (path 3) 3 leaf)) (path 3) ≡ just 3
accepted = refl

refused : find (put (short-path 7) 7 (put (short-path 3) 3 leaf)) (short-path 3) ≡ just 3
refused = refl
