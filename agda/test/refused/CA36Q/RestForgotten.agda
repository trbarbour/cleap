{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36Q: the pruned search has the guard, but not the names of the other statements.
-- expect: UnequalTerms
-- because: [] != names-at s b c l
module CA36Q.RestForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA34A.Asked using (names-at) renaming (Said to Answers)
open import CA35B.Guarded using (except-at)
open import CA36B.Guard using (Help; ask-guard)
open import CA36B.GuardRight using (guard-right)

module _ (h : Help) (k m : Nat) (s : Supply) (b t c u v : Nat) (l : Answers) where

  accepted : ask-guard h k m s b t c u v (names-at s b c l) ≡ search m (names-at s b c l) (except-at s b t c u v)
  accepted = guard-right h k m s b t c u v (names-at s b c l)

  refused : ask-guard h k m s b t c u v [] ≡ search m (names-at s b c l) (except-at s b t c u v)
  refused = guard-right h k m s b t c u v []
