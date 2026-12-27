{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K: a whole exchange. Each event is one reply that arrives. What was lost doesn't
-- occur, and what is repeated occurs twice.
module CA27K.Client where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (answers; status; Status; exhausted; _≤_)
open import CA10E.Budgets using (≤-trans)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic using (_≤ᵇ_; tested; test-true; Means; never)
open import CA13D.Draws using (ended)
open import CA25M.Right using (change-is)
open import CA27K.Accept
open import CA27K.Safe
open import CA27K.Paid

data Event : Set where
  here    : (limit : Nat) → Event            -- the reply to a request made from where the client stands now
  told    : (start limit : Nat) → Event      -- a reply made for this start: early, late or repeated
  foreign : (start limit : Nat) → Event      -- the same for another query, whose target is one more

another : Query → Query
another (paying p t b c) = paying p (suc t) b c

module _ (rule : Rule) (q : Query) where

  reply : Mark → Event → Message Query (Nat × Nat)
  reply (mark n _ _) (here limit)          = serve q n limit
  reply (mark n _ _) (told start limit)    = serve q start limit
  reply (mark n _ _) (foreign start limit) = serve (another q) start limit

  play : Mark → List Event → List (Step (Nat × Nat))
  on   : Step (Nat × Nat) → List Event → List (Step (Nat × Nat))
  play m []       = []
  play m (e ∷ es) = on (accept same rule q m (reply m e)) es
  on (step m d vs) es = step m d vs ∷ play m es

  -- The same replies as a list
  replies : Mark → List Event → List (Message Query (Nat × Nat))
  after   : Step (Nat × Nat) → List Event → List (Message Query (Nat × Nat))
  replies m []       = []
  replies m (e ∷ es) = reply m e ∷ after (accept same rule q m (reply m e)) es
  after (step m _ _) es = replies m es

  play-heard : (m : Mark) (es : List Event) → play m es ≡ heard same rule q m (replies m es)
  play-heard m []       = refl
  play-heard m (e ∷ es) = by (accept same rule q m (reply m e))
    where
    by : (o : Step (Nat × Nat)) → on o es ≡ then same rule q o (after o es)
    by (step m′ d vs) = cong (step m′ d vs ∷_) (play-heard m′ es)

  all-honest : (m : Mark) (es : List Event) → AllHonest same same-right found goes-on (replies m es)
  all-honest m []       = tt
  all-honest m (e ∷ es) = one m e , by (accept same rule q m (reply m e))
    where
    one : (m : Mark) (e : Event) → Honest same same-right found goes-on (reply m e)
    one (mark n _ _) (here limit)          = honest q n limit
    one (mark n _ _) (told start limit)    = honest q start limit
    one (mark n _ _) (foreign start limit) = honest (another q) start limit
    by : (o : Step (Nat × Nat)) → AllHonest same same-right found goes-on (after o es)
    by (step m′ _ _) = all-honest m′ es

  -- Whatever arrives: the rows handed on are the answers under one limit, in order.
  play-exact : (es : List Event) → handed (play nothing-yet es) ≡ before same same-right found goes-on q (known (last nothing-yet (play nothing-yet es)))
  play-exact es = subst (λ ws → handed ws ≡ before same same-right found goes-on q (known (last nothing-yet ws))) (sym (play-heard nothing-yet es))
    (exact same same-right found goes-on q rule (replies nothing-yet es) (all-honest nothing-yet es))

-- For the generated `change`
change-before : (t b c f : Nat) → before same same-right found goes-on (paying 0 t b c) (suc f) ≡ answers (result tied t b c f)
change-before t b c f = sym (cong answers (change-is t b c f))

-- The status can't fall back either: an ended search is ended under every greater limit.
stays-ended : (n f f′ : Nat) → f ≤ f′ → ended (n ≤ᵇ f) ≡ exhausted → ended (n ≤ᵇ f′) ≡ exhausted
stays-ended n f f′ l = by (n ≤ᵇ f) (tested n f)
  where
  by : (d : Bool) → Means n f d → ended d ≡ exhausted → ended (n ≤ᵇ f′) ≡ exhausted
  by true  k _ = cong ended (test-true n f′ (≤-trans n f f′ k l))
  by false k ()
