{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20A: the client's payments in their order, and its status, are those of the
-- generated query of CA11H, for every target, both bounds, every budget and every fuel. So
-- are the controls', and no equation about results tells them apart.
module CA20A.Right where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime using (Status; cut; exhausted; Outcome; outcome; answers; status)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA19G.Tools using (Result; result; as-outcome)
open import CA19G.Payment using (asked; asked-right)
open import CA19H.Rule using (rule)
open import CA19H.Right using (rule-right)
open import CA20A.Client

payments-right : (t b c k m : Nat) → payments (asked true false t b c k m) ≡ answers (outcome-of tied t b c m)
payments-right t b c k m = trans (projected (asked true false t b c k m)) (cong answers (asked-right true false t b c k m))
  where
  projected : {A : Set} (r : Result A) → payments r ≡ answers (as-outcome r)
  projected (result _ _) = refl

private
  whole : {A : Set} (o : Outcome A) {xs : List A} {s : Status} → xs ≡ answers o → s ≡ status o → outcome xs s ≡ o
  whole (outcome _ _) refl refl = refl

  after-same : (w s : Status) → after w s ≡ s
  after-same exhausted s = refl
  after-same cut       s = refl

fast-right : (t b c k m : Nat) → as-outcome (fast t b c k m) ≡ outcome-of tied t b c m
fast-right t b c k m = whole (outcome-of tied t b c m) (payments-right t b c k m) (rule-right t b c m)

-- What the budget of the solver is, isn't seen.
any-budget : (t b c k k′ m : Nat) → as-outcome (fast t b c k m) ≡ as-outcome (fast t b c k′ m)
any-budget t b c k k′ m = trans (fast-right t b c k m) (sym (fast-right t b c k′ m))

reference-first-same : (t b c k m : Nat) → reference-first t b c k m ≡ fast t b c k m
reference-first-same t b c k m = cong (result _) (after-same (status (outcome-of tied t b c m)) (rule b c m))

settlement-first-same : (t b c k m : Nat) → settlement-first t b c k m ≡ fast t b c k m
settlement-first-same t b c k m = cong (result _) (after-same (settled-status (asked true false t b c k m)) (rule b c m))

walk-again-same : (t b c k m : Nat) → walk-again t b c k m ≡ fast t b c k m
walk-again-same t b c k m = cong (result _) (after-same (ended (payments (asked true false t b c k m))) (rule b c m))
