{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21D, small numbers checked with small allowances. `deep` has the answers 2 and 1,
-- after 3 and 8 of its 9 transitions, with the first limit 1.
--
-- And a checker that is wrong: out of allowance, it says that the number is invalid.
module CA21D.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA19J.Controls using (hasty; patient)
open import CA20J.Checkpoint
open import CA21D.Checking
open import CA21D.Reading
open import CA21D.Right

-- What a client sees of a check: the answers with the status, or that it is invalid, or how
-- many transitions are missing.
data Seen : Set where
  answers-are : List Nat → Status → Seen
  refused     : Seen
  missing     : Nat → Seen

seen : {first : Nat} {t : Tree Nat} {T : Nat} → Checked first t T → Seen
seen (success (vs , y))         = answers-are vs (state-of y)
seen invalid                    = refused
seen (pending (r left-from _)) = missing (suc r)

checked : Nat → List Nat → Seen
checked T ws = seen (in-parts ws (start 1 deep T))

huge : Nat
huge = 1000000000000000000000000000000

opaque
  unfolding continue more-is

  -- T = 0 is settled before any call. Any other number needs an allowance.
  nothing-to-do : start 1 deep 0 ≡ success ([] , by-rounds 1 deep)
  nothing-to-do = refl
  no-allowance : (checked 3 [] ≡ missing 3) × (checked 3 (0 ∷ 0 ∷ []) ≡ missing 3)
  no-allowance = refl , refl

  -- One transition short, just enough, and more than enough.
  around-it : (checked 3 (2 ∷ []) ≡ missing 1) × ((checked 3 (3 ∷ []) ≡ answers-are (2 ∷ []) cut) × (checked 3 (100 ∷ []) ≡ answers-are (2 ∷ []) cut))
  around-it = refl , (refl , refl)

  -- The whole search, in one call, in two and in nine.
  at-the-end : (checked 9 (9 ∷ []) ≡ answers-are (2 ∷ 1 ∷ []) exhausted) × ((checked 9 (4 ∷ 5 ∷ []) ≡ answers-are (2 ∷ 1 ∷ []) exhausted)
    × (checked 9 (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) ≡ answers-are (2 ∷ 1 ∷ []) exhausted))
  at-the-end = refl , (refl , refl)

  -- One past the end is refused with the last transition of the search, and so is a number
  -- that no machine could count to.
  past-the-end : (checked 10 (8 ∷ []) ≡ missing 2) × ((checked 10 (9 ∷ []) ≡ refused) × (checked huge (9 ∷ []) ≡ refused))
  past-the-end = refl , (refl , refl)
  still-open : checked huge (8 ∷ []) ≡ missing 999999999999999999999999999992
  still-open = refl
  its-cost : (made-in (100 ∷ 100 ∷ []) (start 1 deep huge) ≡ 9) × (made-in (2 ∷ 2 ∷ 2 ∷ []) (start 1 deep 3) ≡ 3)
  its-cost = refl , refl

  -- The number of another history. Nothing shows the mix-up: both are valid, with one answer.
  another-history : ((checkpoint 1 deep hasty ≡ having-spent 3) × (checkpoint 1 deep patient ≡ having-spent 6)) × (checked 3 (100 ∷ []) ≡ checked 6 (100 ∷ []))
  another-history = (refl , refl) , refl

------------------------------------------------------------------------
-- Wrong on purpose: out of allowance, so invalid

hurried : {first : Nat} {t : Tree Nat} {T : Nat} → Nat → Checked first t T → Checked first t T
hurried w v = give-up (continue w v)
  where
  give-up : Checked _ _ _ → Checked _ _ _
  give-up (pending _) = invalid
  give-up v           = v

three : Checked 1 deep 3
three = start 1 deep 3

opaque
  unfolding continue more-is

  says-no : answered 1 deep 3 (hurried 2 three) ≡ just nothing
  says-no = refl
  is-real : resume {first = 1} {t = deep} (having-spent 3) ≡ just (serve hasty (by-rounds 1 deep))
  is-real = refl

-- `never-wrong` for one call can't be proved of it.
hurried-wrong : ((w : Nat) (x : Maybe (List Nat × Session Nat)) → answered 1 deep 3 (hurried w three) ≡ just x → x ≡ resume {first = 1} {t = deep} (having-spent 3)) → ⊥
hurried-wrong h = subst (λ { nothing → ⊤ ; (just _) → ⊥ }) (trans (h 2 nothing says-no) is-real) tt

------------------------------------------------------------------------
-- Reading

-- 49 is the code of 1, 48 that of 0, and 45 that of a minus.
limits : (read 3 (49 ∷ 48 ∷ 48 ∷ []) ≡ number 100) × ((read 3 (49 ∷ 48 ∷ 48 ∷ 48 ∷ []) ≡ too-long) × ((read 3 (45 ∷ 49 ∷ []) ≡ no-number) × (read 3 [] ≡ no-number)))
limits = refl , (refl , (refl , refl))
