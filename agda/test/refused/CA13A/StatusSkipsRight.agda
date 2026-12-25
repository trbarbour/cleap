{-# OPTIONS --safe --cubical-compatible #-}

-- After a cut on the left the status is known, and with a `join` that waits it costs nothing on the right. The
-- stream's status costs all of it.
-- expect: UnequalTerms
-- because: 23 != 5
module CA13A.StatusSkipsRight where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Work using (for-status; to-end; trace)
open import CA13A.Trees

accepted : for-status 4 [] (grow cut-left 3) ≡ 5
accepted = refl

refused : to-end (trace 4 (grow cut-left 3)) ≡ 5
refused = refl
