{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, the controls: the ends, a tie, zero, impossible totals, a complete list under a cut, a
-- filter that moves places, and what a constant view hides.
module CA14F.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (outcome; Status; exhausted; cut; answers; status; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA12D.Numbers
open import CA12D.Interval using (Payment)
open import CA12D.Replay using (reference; filter; put)
open import CA14F.Lists
open import CA14F.Occurrences
open import CA14F.Projected
open import CA14F.Ranked
open import CA14F.Rank

-- What a selection says, without its proofs.
data Said : Set where
  no-such : Said                            -- out of range
  costs   : (more : Nat) → Said             -- above budget: how much fuel is missing
  got     : Labelled Payment → Said

said : {t b c fuel r : Nat} → Selected t b c fuel r → Said
said (beyond _)                               = no-such
said {t} {b} {c} {fuel} {r} (dear _ _)        = costs (charged t b c r - (t + fuel))
said {t} {b} {c} {r = r} (chosen _ _)         = got (occurrence t b c r)

ask : (t b c fuel r : Nat) → Said
ask t b c fuel r = said (select t b c fuel r)

------------------------------------------------------------------------
-- 6 with at most 4 ones and 3 twos: (4 , 1), (2 , 2) and (0 , 3), for 4, 5 and 5

all-three : reference 6 4 3 7 ≡ outcome ((4 , 1) ∷ (2 , 2) ∷ (0 , 3) ∷ []) exhausted
all-three = refl

-- The first is there at 4, and the last two tie.
at-4 : (ask 6 4 3 4 0 ≡ got (false ∷ true ∷ true ∷ false ∷ [] , 4 , 1)) × (ask 6 4 3 4 1 ≡ costs 1) × (ask 6 4 3 4 2 ≡ costs 1) × (ask 6 4 3 4 3 ≡ no-such)
at-4 = refl , refl , refl , refl

at-5 : (ask 6 4 3 5 1 ≡ got (true ∷ true ∷ false ∷ true ∷ false ∷ [] , 2 , 2)) × (ask 6 4 3 5 2 ≡ got (true ∷ true ∷ true ∷ true ∷ false ∷ [] , 0 , 3)) × (ask 6 4 3 5 3 ≡ no-such)
at-5 = refl , refl , refl

tie : (charged 6 4 3 1 ≡ 11) × (charged 6 4 3 2 ≡ 11)
tie = refl , refl

-- The list is complete at 5, and the search is cut until 7.
complete-and-cut : (reference 6 4 3 5 ≡ outcome (answers (reference 6 4 3 7)) cut) × (status (reference 6 4 3 6) ≡ cut)
complete-and-cut = refl , refl

-- A selection doesn't say whether the search has ended: the same answers at two budgets, and two statuses.
says-nothing-of-the-end : (rule : (Nat → Said) → Status) → ((f g : Nat → Said) → ((r : Nat) → f r ≡ g r) → rule f ≡ rule g)
                        → ((fuel : Nat) → rule (ask 6 4 3 fuel) ≡ status (reference 6 4 3 fuel)) → ⊥
says-nothing-of-the-end rule same h = differ (trans (sym (h 5)) (trans (same (ask 6 4 3 5) (ask 6 4 3 7) agree) (h 7)))
  where
  differ : cut ≡ exhausted → ⊥
  differ ()
  agree : (r : Nat) → ask 6 4 3 5 r ≡ ask 6 4 3 7 r
  agree zero                = refl
  agree (suc zero)          = refl
  agree (suc (suc zero))    = refl
  agree (suc (suc (suc r))) = refl

------------------------------------------------------------------------
-- 120 with at most 120 ones and 60 twos, where the list isn't written out

private
  kind : Said → Nat × Payment
  kind no-such       = 0 , 0 , 0
  kind (costs more)  = 1 , more , 0
  kind (got (_ , v)) = 2 , v

ends : (kind (ask 120 120 60 61 0) ≡ (2 , 120 , 0)) × (kind (ask 120 120 60 60 0) ≡ (1 , 1 , 0)) × (kind (ask 120 120 60 121 60) ≡ (2 , 0 , 60))
     × (kind (ask 120 120 60 120 60) ≡ (1 , 1 , 0)) × (kind (ask 120 120 60 500 61) ≡ (0 , 0 , 0))
ends = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- Zero

-- Nothing to pay is a payment. With coins allowed it costs both draws in full.
nothing-to-pay : (ask 0 0 0 0 0 ≡ got ([] , 0 , 0)) × (ask 0 2 1 2 0 ≡ costs 1) × (ask 0 2 1 3 0 ≡ got (true ∷ true ∷ true ∷ [] , 0 , 0)) × (ask 0 2 1 3 1 ≡ no-such)
nothing-to-pay = refl , refl , refl , refl

zero-bounds : (ask 4 0 3 2 0 ≡ got (true ∷ false ∷ [] , 0 , 2)) × (ask 4 4 0 1 0 ≡ got (false ∷ [] , 4 , 0)) × (ask 4 4 0 1 1 ≡ no-such)
zero-bounds = refl , refl , refl

------------------------------------------------------------------------
-- Impossible totals: every rank is out of range, at every budget

-- 241 is one more than all coins, and 5 can't be made of twos.
impossible : (size 241 120 60 ≡ 0) × (size 5 0 9 ≡ 0)
impossible = refl , refl

never : (fuel r : Nat) → ask 5 0 9 fuel r ≡ no-such
never fuel r = refl

------------------------------------------------------------------------
-- A filter moves places in general

private
  ends-only : Nat → Bool
  ends-only (suc zero) = false
  ends-only _          = true

-- The third entry comes second, and nothing is third.
moved : (filter ends-only (0 ∷ 1 ∷ 2 ∷ []) ≡ 0 ∷ 2 ∷ []) × (kept-before ends-only (0 ∷ 1 ∷ 2 ∷ []) 2 ≡ 1) × (nth (filter ends-only (0 ∷ 1 ∷ 2 ∷ [])) 2 ≡ nothing)
moved = refl , refl , refl

-- So `Ranked.rank-kept` is about these charges, and not about filters.
no-general-law : ({A : Set} (q : A → Bool) (xs : List A) (n : Nat) {v : A} → nth xs n ≡ just v → Holds (q v) → nth (filter q xs) n ≡ just v) → ⊥
no-general-law h = absent (h ends-only (0 ∷ 1 ∷ 2 ∷ []) 2 {2} refl tt)
  where
  absent : nothing ≡ just 2 → ⊥
  absent ()

------------------------------------------------------------------------
-- A constant view

-- Two payments, one bare list; the labels still tell them apart, and say which payment each one was.
hidden : (bare (answers (reference 2 2 0 2)) ≡ bare (answers (reference 2 0 1 2)))
       × (answers (shown constant 6 4 3 5) ≡ (false ∷ true ∷ true ∷ false ∷ [] , tt) ∷ (true ∷ true ∷ false ∷ true ∷ false ∷ [] , tt) ∷ (true ∷ true ∷ true ∷ true ∷ false ∷ [] , tt) ∷ [])
       × (payment-of 4 3 (true ∷ true ∷ false ∷ true ∷ false ∷ []) ≡ (2 , 2))
hidden = refl , refl , refl

-- The bare list doesn't show the order either.
order-hidden : bare ((4 , 1) ∷ (2 , 2) ∷ []) ≡ bare ((2 , 2) ∷ (4 , 1) ∷ [])
order-hidden = refl
