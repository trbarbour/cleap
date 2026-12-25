{-# OPTIONS --safe --cubical-compatible #-}

-- The new raise takes a transition for each choice that waits. So the old number of
-- transitions doesn't lead to the old state. The four that wait here have to be added.
-- expect: UnequalTerms
-- because: opening
module CA17B.SameQuota where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine using (module Keep)
open import CA17B.Machine
open import CA17B.Same
open import CA17B.Controls using (leaves)

after : Keep.State Nat
after = Keep.resume 7 (Keep.start 2 [] leaves)

accepted : resume (4 + 3) (raise 0 (lift after)) ≡ lift (Keep.resume 3 (Keep.raise 0 after))
accepted = raised 0 3 after tt

refused : resume 3 (raise 0 (lift after)) ≡ lift (Keep.resume 3 (Keep.raise 0 after))
refused = refl
