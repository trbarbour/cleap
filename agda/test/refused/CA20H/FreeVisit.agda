{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20H: the boundary must still do what it is put around. A step that only passes the
-- report on searches once as well, and loses the count of nodes.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA20H.FreeVisit where

open import Kics.Base
open import CA15E.Prune
open import CA18B.Payment using (pruned)

accepted : visits (visit (pruned 4 4 2 99 6)) ≡ suc (visits (pruned 4 4 2 99 6))
accepted = refl

wrong : visits (visit (pruned 4 4 2 99 6)) ≡ visits (pruned 4 4 2 99 6)
wrong = refl
