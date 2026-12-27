{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25N, sequences in which something of the allowance is given back before each call. The
-- answers stay right. But then the work of all tests has no bound that is independent of the
-- number of calls, so such a sequence keeps no allowance (`Controls`).
module CA25N.Restored where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import Kics.Runtime
open import CA20L.Priced
open import CA23K.Inspect using (Finding)
open import CA25N.Purse
open import CA25N.Series

-- From the allowance and what is left, to what the next call gets
Again : Set
Again = Purse → Purse → Purse

both-again comparisons-again as-left : Again
both-again        p q = p
comparisons-again p q = purse (looks q) (compares p)
as-left           p q = q

module _ {A B : Set} (again : Again) (r : Rule) (p : Purse) where

  -- Each call's finding, and what is left after it
  trail : Purse → List (Job A B) → List (Finding × Purse)
  trail q []       = []
  trail q (j ∷ js) = go (again p q)
    module Trail where
    from : Purse → Finding → List (Finding × Purse)
    from now v = (v , goes-on r now v) ∷ trail (goes-on r now v) js
    go : Purse → List (Finding × Purse)
    go now = from now (finds r now j)

  used-by : Purse → List (Job A B) → List Purse
  used-by q []       = []
  used-by q (j ∷ js) = bill r (again p q) j ∷ used-by (afterwards r (again p q) j) js

used-as-left : {A B : Set} (r : Rule) (p q : Purse) (js : List (Job A B)) → used-by as-left r p q js ≡ bills r q js
used-as-left r p q []       = refl
used-as-left r p q (j ∷ js) = cong (bill r q j ∷_) (used-as-left r p (afterwards r q j) js)

module Given-back {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) (again : Again) (r : Rule) (p : Purse) where
  open Answers f use h

  series-by : Purse → List (Job A B) → List (Step C)
  series-by q []       = []
  series-by q (j ∷ js) = go (ask r (again p q) j)
    module Series-by where
    go : Step C → List (Step C)
    go s = s ∷ series-by (still s) js

  by-right : (fits : (m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b)))
           → (q : Purse) (js : List (Job A B)) → each result (series-by q js) ≡ each searched js
  by-right fits q []       = refl
  by-right fits q (j ∷ js) = trans (cong (_∷ each result (series-by (afterwards r (again p q) j) js)) (ask-right fits r (again p q) j)) (cong (searched j ∷_) (by-right fits (afterwards r (again p q) j) js))
