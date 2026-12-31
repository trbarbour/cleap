{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B: a subtree is skipped as soon as x is u, whatever y is.
-- expect: UnequalTerms
-- because: && all-are δ (Y s b t c) (just v)
module CA36B.OnlyX where

open import Kics.Base
open import Kics.Runtime
open import CA18B.Hints using (size; key)
open import CA20F.Support using (support)
open import CA35A.Settling using (X; Y)
open import CA35B.Guarded using (except-at)
open import CA36B.Forced
open import CA36B.Guard
open import CA36B.GuardRight
open import CA36B.Right using (Dead-right)

module _ (s : Supply) (b t c u v k : Nat) where

  private ks = support (the-point s b t c u v)

  accepted : Dead-right (size ks) (key ks) k false (forced (X s b t c) (Y s b t c) u v) (except-at s b t c u v)
  accepted = forced-off s b t c u v

  refused : Dead-right (size ks) (key ks) k false (λ δ → all-are δ (X s b t c) (just u)) (except-at s b t c u v)
  refused = forced-off s b t c u v
