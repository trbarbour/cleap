{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12D: the review's targets, the boundary cases, how many pairs each side
-- tries, and what goes wrong with a nearby but different definition.
module CA12D.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; from; to)
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; answers; status; both; join; _≤_; ≤-refl; ≤-suc)
open import CA10F.Closed using (walk; single)
open import CA12D.Numbers
open import CA12D.Interval
open import CA12D.Replay
open import Agda.Builtin.Nat using (_*_)

size : {A : Set} → List A → Nat
size []       = zero
size (_ ∷ xs) = suc (size xs)

summary : Outcome Payment → Nat × Status
summary o = size (answers o) , status o

-- The two sides are fixed first, so that Agda has nothing to guess when it computes.
same-summary : (t b c fuel : Nat) → summary (reference t b c fuel) ≡ summary (replay t b c fuel)
same-summary t b c fuel = cong summary (same-outcome t b c fuel)

------------------------------------------------------------------------
-- Target 120 with at most 120 ones and 60 twos. The replay computes, and
-- `same-outcome` carries the result over to the reference.

at-90 : summary (reference 120 120 60 90) ≡ (29 , cut)
at-90 = trans (same-summary 120 120 60 90) refl

-- All 61 are there at 121, and the search doesn't know it before 180.
at-121 : reference 120 120 60 121 ≡ outcome (interval 120 120 60) cut
at-121 = same-outcome 120 120 60 121

at-121-size : summary (reference 120 120 60 121) ≡ (61 , cut)
at-121-size = trans (same-summary 120 120 60 121) refl

-- The last two both cost 121: the final zero comes free, so (0 , 60) costs no more than (2 , 59).
at-120-size : summary (reference 120 120 60 120) ≡ (59 , cut)
at-120-size = trans (same-summary 120 120 60 120) refl

last-two : (price 120 120 60 (2 , 59) ≡ 121) × (price 120 120 60 (0 , 60) ≡ 121)
last-two = refl , refl

at-179 : status (reference 120 120 60 179) ≡ cut
at-179 = stays-cut 120 120 60 179 (≤-refl 180)

at-180 : reference 120 120 60 180 ≡ outcome (interval 120 120 60) exhausted
at-180 = all-returned 120 120 60 180 (≤-refl 180)

------------------------------------------------------------------------
-- Target 241 is one more than all coins together

out-of-range : (v : Payment) → Solution 241 120 60 v → ⊥
out-of-range v s = from (interval≅ 241 120 60 {v}) s

at-241 : (fuel : Nat) → suc fuel ≤ 180 → reference 241 120 60 fuel ≡ outcome [] cut
at-241 fuel = refuted-is-cut 241 120 60 fuel out-of-range

at-241-late : reference 241 120 60 180 ≡ outcome [] exhausted
at-241-late = all-returned 241 120 60 180 (≤-refl 180)

-- An outcome that is exhausted as soon as there is a refutation isn't the reference's.
Hasty : (Nat → Nat → Nat → Nat → Outcome Payment) → Set
Hasty engine = (t b c fuel : Nat) → ((v : Payment) → Solution t b c v → ⊥) → status (engine t b c fuel) ≡ exhausted

no-shortcut : (engine : Nat → Nat → Nat → Nat → Outcome Payment) → Hasty engine
            → ((t b c fuel : Nat) → engine t b c fuel ≡ reference t b c fuel) → ⊥
no-shortcut engine hasty same = differ (trans (sym (hasty 241 120 60 90 out-of-range)) (cong status (trans (same 241 120 60 90) (at-241 90 _))))
  where
  differ : exhausted ≡ cut → ⊥
  differ ()

------------------------------------------------------------------------
-- Boundary cases, computed on both sides

-- Nothing to pay: one solution, also without coins, and then without fuel.
nothing-to-pay : (interval 0 3 2 ≡ (0 , 0) ∷ []) × (reference 0 0 0 0 ≡ outcome ((0 , 0) ∷ []) exhausted)
nothing-to-pay = refl , refl

-- One zero bound. The last zero comes free with 1, so (0 , 2) costs 1 and (4 , 0) costs 1.
zero-bounds : (reference 4 0 3 2 ≡ outcome ((0 , 2) ∷ []) cut) × (reference 4 0 3 1 ≡ outcome [] cut)
            × (reference 4 4 0 1 ≡ outcome ((4 , 0) ∷ []) cut) × (reference 4 4 0 4 ≡ outcome ((4 , 0) ∷ []) exhausted)
zero-bounds = refl , refl , refl , refl

-- In range, and still nothing: an odd target without ones, and 4 of at most 1 and 1 coins.
parity-gap : (interval 5 0 9 ≡ []) × (reference 5 0 9 9 ≡ outcome [] exhausted) × (reference 5 0 9 8 ≡ outcome [] cut)
parity-gap = refl , refl , refl

too-few-coins : (interval 4 1 1 ≡ []) × (reference 4 1 1 2 ≡ outcome [] exhausted)
too-few-coins = refl , refl

-- The mathematical interface has no fuel in it, and answers where every small search is cut.
solved-examples : (payments-of (solve 5 3 2) ≡ (3 , 1) ∷ (1 , 2) ∷ []) × (payments-of (solve 241 120 60) ≡ [])
solved-examples = refl , refl

------------------------------------------------------------------------
-- How many pairs are tried

-- The draws of the reference with something counted in place of the test.
tried : (b c fuel : Nat) → Nat
tried b c fuel = size (answers (walk fuel b λ _ left → walk left c λ _ _ → single tt))

private
  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  sized : {A : Set} (o o′ : Outcome A) {m n : Nat} → size (answers o) ≡ m → size (answers o′) ≡ n → size (answers (join o o′)) ≡ m + n
  sized o o′ refl refl = size-++ (answers o) (answers o′)

  below : (k m f : Nat) → k + m ≤ f → m ≤ f
  below zero    m f       p = p
  below (suc k) m (suc f) p = ≤-suc m f (below k m f p)

  inner : (c f : Nat) → c ≤ f → size (answers (walk f c λ _ _ → single tt)) ≡ suc c
  inner zero    f       p = refl
  inner (suc c) (suc f) p = sized (single tt) (walk f c λ _ _ → single tt) refl (inner c f p)

-- With fuel enough for the longest path the reference tests the whole grid,
tried-all : (b c fuel : Nat) → b + c ≤ fuel → tried b c fuel ≡ suc b * suc c
tried-all zero    c f       p = trans (inner c f p) (sym (+-zero (suc c)))
tried-all (suc b) c (suc f) p = sized (walk f c λ _ _ → single tt) (walk f b λ _ left → walk left c λ _ _ → single tt)
  (inner c f (below b c f p)) (tried-all b c f p)

-- and the solver looks at one y for each solution. This is the number of them.
candidates : (t b c : Nat) → Nat
candidates t b c = suc (highest t c) - lowest t b

candidates-counted : (t b c : Nat) → size (interval t b c) ≡ candidates t b c
candidates-counted t b c = trans (cong size (unguarded t (lowest t b) (highest t c))) (long t (lowest t b) _)
  where
  long : (t y n : Nat) → size (payments t y n) ≡ n
  long t y zero    = refl
  long t y (suc n) = cong suc (long t (suc y) n)

grid-and-interval : (tried 120 60 180 ≡ 7381) × (candidates 120 120 60 ≡ 61) × (candidates 241 120 60 ≡ 0)
grid-and-interval = tried-all 120 60 180 (≤-refl 180) , refl , refl

------------------------------------------------------------------------
-- Nearby definitions that are wrong

-- The test by a difference that stops at 0 accepts every pair that pays too much.
lenient : (t x y : Nat) → Bool
lenient t x y = (t - (x + twice y)) == 0

overpaid : (lenient 3 0 2 ≡ true) × (Solution 3 0 2 (0 , 2) → ⊥)
overpaid = refl , λ { (_ , _ , ()) }

-- A price without its last two terms would return (1 , 0) of target 1 for nothing.
flat : (t b c : Nat) → Payment → Nat
flat t b c (x , y) = (b + (c + y)) - t

flat-is-too-low : (flat 1 1 0 (1 , 0) ≡ 0) × (price 1 1 0 (1 , 0) ≡ 1) × (reference 1 1 0 0 ≡ outcome [] cut)
flat-is-too-low = refl , refl , refl

-- The greatest price of a solution doesn't tell when the search is finished.
early : (price 4 2 1 (2 , 1) ≡ 2) × (reference 4 2 1 2 ≡ outcome (interval 4 2 1) cut) × (reference 4 2 1 3 ≡ outcome (interval 4 2 1) exhausted)
early = refl , refl , refl

-- The walk takes the greatest x first, and so the least y.
order : reference 4 4 2 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted
order = refl
