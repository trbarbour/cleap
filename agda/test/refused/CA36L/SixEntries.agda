{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L: a triple that is asked for in all six orders has one entry, and not six.
-- expect: UnequalTerms
-- because: 1 != 6 of type Nat
module CA36L.SixEntries where

open import Kics.Base
open import CA15C.Finite using (size)
import CA35K.Controls as K
open import CA33F.Tail using (every)
open import CA36L.Controls

entries-after : List P.Turn → Nat
entries-after ws = size (Seen.kept (P.after-turns ws))

accepted : entries-after (P.offer (every asks (every-order K.p₀ K.p₃ K.p₅)) ∷ P.second 6 ∷ []) ≡ 1
accepted = refl

refused : entries-after (P.offer (every asks (every-order K.p₀ K.p₃ K.p₅)) ∷ P.second 6 ∷ []) ≡ 6
refused = refl
