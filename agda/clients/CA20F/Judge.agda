{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F, what runs: the status of a pruned search, by evidence that is kept apart
-- from the solver's unknowns. For each skipped subtree the evidence says whether the
-- reference surely ends there. Where it doesn't say so, the status is unknown, with the
-- reason, and settling it takes the reference.
module CA20F.Judge where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA15E.Sound using (Each; reference; owing)
open import CA18B.Hints using (size; key)

data Why : Set where
  no-evidence     : Why
  too-little-fuel : Why

data Verdict : Set where
  it-is   : Status → Verdict
  unknown : Why → Verdict

-- The keys that are counted, if there is evidence at all
Priced : Set
Priced = Maybe (List ID)

why : Priced → Why
why nothing  = no-evidence
why (just _) = too-little-fuel

-- A verdict is right for an outcome if the status that it tells is the outcome's.
Right : {A : Set} → Verdict → Outcome A → Set
Right (it-is s)   o = s ≡ status o
Right (unknown _) o = ⊤

module _ {n : Nat} {A : Set} where

  -- Fuel for every counted key that is still open
  ends : Priced → Skip n A → Bool
  ends nothing   u = false
  ends (just js) u = at-most (opens (size js) (key js) (decisions u)) (fuel u)

  all-end : Priced → List (Skip n A) → Bool
  all-end js []       = true
  all-end js (u ∷ us) = ends js u && all-end js us

  says : Status → Bool → Why → Verdict
  says cut       _     w = it-is cut
  says exhausted true  w = it-is exhausted
  says exhausted false w = unknown w

  judge : Priced → Report n A → Verdict
  judge js R = says (walked R) (all-end js (skipped R)) (why js)

  settle-one : Bool → Skip n A → Status
  settle-one true  u = exhausted
  settle-one false u = status (search (fuel u) (decisions u) (erase (subtree u)))

  settle : Priced → List (Skip n A) → Status
  settle js []       = exhausted
  settle js (u ∷ us) = both (settle-one (ends js u) u) (settle js us)

  finish : Priced → Report n A → Outcome A
  finish js R = outcome (found R) (both (walked R) (settle js (skipped R)))

  ----------------------------------------------------------------------
  -- Evidence that is right for each skipped subtree gives the right status.

  Sure : Priced → Skip n A → Set
  Sure js u = ends js u ≡ true → exhausted ≡ status (reference u)

  settle-right : (js : Priced) (us : List (Skip n A)) → Each (Sure js) us → settle js us ≡ owing us
  settle-right js []       _       = refl
  settle-right js (u ∷ us) (h , r) = trans (cong (λ s → both s (settle js us)) (one (ends js u) h)) (cong (both (status (reference u))) (settle-right js us r))
    where
    one : (b : Bool) → (b ≡ true → exhausted ≡ status (reference u)) → settle-one b u ≡ status (reference u)
    one true  h = h refl
    one false h = refl

  judge-right : (js : Priced) (R : Report n A) (o : Outcome A) → both (walked R) (settle js (skipped R)) ≡ status o → Right (judge js R) o
  judge-right js R o e = by (walked R) (all-end js (skipped R)) (ended (skipped R)) e
    where
    ended : (us : List (Skip n A)) → all-end js us ≡ true → exhausted ≡ settle js us
    ended []       e = refl
    ended (u ∷ us) e = go (ends js u) e
      where
      go : (b : Bool) → (b && all-end js us) ≡ true → exhausted ≡ both (settle-one b u) (settle js us)
      go true  e = ended us e
      go false ()
    by : (w : Status) (b : Bool) → (b ≡ true → exhausted ≡ settle js (skipped R)) → both w (settle js (skipped R)) ≡ status o → Right (says w b (why js)) o
    by cut       b     f e = e
    by exhausted true  f e = trans (f refl) e
    by exhausted false f e = tt
