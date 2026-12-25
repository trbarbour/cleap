{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, the theorem: the direct outcome is the reference's, for every target, both
-- bounds, every budget of the solver and every fuel. `result tied` is the search of the
-- generated tree. Step CA18B's `tree-seen` says that this tree is the guard's, and step
-- CA13D's `change-ends` gives its status. No hypothesis on keys is left: CA11H's `closed`
-- has shown that the two numbers are drawn at different places of the supply.
module CA19H.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Meaning.Demand using (nat; _⊗_)
open import Search.Certificate using (Certificate)
open import CA11H.Workload using (tied; tree; result)
open import CA11H.Linked using (source-of)
open import CA13D.Tied using (change-ends)
open import CA18B.Payment using (answers-kept; settled-report; same-result; pruned-certified)
open import CA19H.Rule
open import CA19H.Direct

private
  whole : {A : Set} (o : Outcome A) {xs : List A} {s : Status} → xs ≡ answers o → s ≡ status o → outcome xs s ≡ o
  whole (outcome _ _) refl refl = refl

rule-right : (t b c m : Nat) → rule b c m ≡ status (result tied t b c m)
rule-right t b c m = sym (change-ends t b c m)

direct-right : (t b c k m : Nat) → direct t b c k m ≡ result tied t b c m
direct-right t b c k m = whole (result tied t b c m) (answers-kept t b c k m) (rule-right t b c m)

-- So it is also what CA18B says after settling, and it has the same certificate for the
-- generated source term.
as-settled : (t b c k m : Nat) → direct t b c k m ≡ settled-report t b c k m
as-settled t b c k m = trans (direct-right t b c k m) (sym (same-result t b c k m))

direct-certified : (t b c k m : Nat) → Certificate {nat ⊗ nat} (source-of tied t b c) (tree tied t b c) m (direct t b c k m)
direct-certified t b c k m = subst (Certificate {nat ⊗ nat} (source-of tied t b c) (tree tied t b c) m) (sym (as-settled t b c k m)) (pruned-certified t b c k m)

-- The control has the same value everywhere, so no equation between outcomes tells it
-- from `direct`. Only counting what the compiled programs do can.
walking-same : (t b c k m : Nat) → walking t b c k m ≡ direct t b c k m
walking-same t b c k m = cong (outcome _) (by (status (result tied t b c m)) (rule b c m))
  where
  by : (p s : Status) → after-walk p s ≡ s
  by exhausted s = refl
  by cut       s = refl
