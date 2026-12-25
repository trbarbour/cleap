{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the controls: the counterexample at a coin worth 1, the cases at the edges, and why
-- a span, however exact, doesn't say that a search has ended.
module CA13D.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic
open import CA13D.Draws
open import CA13D.Threshold
open import CA13D.General
open import CA13D.Tied

------------------------------------------------------------------------
-- A coin worth 1: one 1 and up to two such coins for 2, with a budget of 2

-- The first solution is (1 , 1) at a price of 3, and the next is (0 , 2) at a price of 2.
one-first : due 0 2 1 2 1 ≡ 2 + 3
one-first = refl

one-next : due 0 2 1 2 2 ≡ 2 + 2
one-next = refl

falls-at-one : ((t b c y z : Nat) → y ≤ z → due 0 t b c y ≤ due 0 t b c z) → ⊥
falls-at-one h = h 2 1 2 1 2 tt

-- So a scan that stops at the first solution it can't afford loses the only one that it can.
scan : (m t b c fuel : Nat) → List Nat → List Nat
scan m t b c fuel []       = []
scan m t b c fuel (y ∷ ys) = choose (due m t b c y ≤ᵇ (t + fuel)) (y ∷ scan m t b c fuel ys) []

one-lost : (scan 0 2 1 2 2 (coins (solutions 0 2 1 2)) ≡ []) × (request 0 2 1 2 2 ≡ outcome ((0 , 2) ∷ []) cut)
one-lost = refl , refl

-- And no span from the first solution on is right there.
one-no-prefix : (last count : Nat) → ((y : Nat) → Within (span (lowest 0 2 1) last count) y → Affordable 0 2 1 2 2 y)
              → ((y : Nat) → Affordable 0 2 1 2 2 y → Within (span (lowest 0 2 1) last count) y) → ⊥
one-no-prefix zero       n f g = snd (g 2 ((tt , tt , tt) , tt))
one-no-prefix (suc last) n f g = snd (f 1 (tt , tt))

------------------------------------------------------------------------
-- No solution

-- If there is no solution at all there is no affordable one, for any budget.
nothing-affordable : (p t b c fuel : Nat) → solutions (suc p) t b c ≡ none → affordable p t b c fuel ≡ none
nothing-affordable p t b c fuel e = empty (affordable p t b c fuel) (proper p t b c fuel) λ y i →
  subst (λ s → Within s y) e (solutions-from (suc p) t b c y (fst (sound p t b c fuel y i)))
  where
  empty : (s : Span) → Proper s → ((y : Nat) → Within s y → ⊥) → s ≡ none
  empty none               w h = refl
  empty (span first last n) (l , _) h = ⊥-elim (h first (≤-refl first , l))

-- A target above all, and one that falls between two sums.
too-much : (fuel : Nat) → affordable 0 241 120 60 fuel ≡ none
too-much fuel = nothing-affordable 0 241 120 60 fuel refl

between : (fuel : Nat) → affordable 0 1 0 1 fuel ≡ none
between fuel = nothing-affordable 0 1 0 1 fuel refl

------------------------------------------------------------------------
-- The edges, and a cut in the middle

no-money : affordable 0 0 0 0 0 ≡ span 0 0 1
no-money = refl

no-coins : affordable 0 5 7 0 10 ≡ span 0 0 1
no-coins = refl

no-ones : affordable 0 6 0 5 10 ≡ span 3 3 1
no-ones = refl

below-all first-alone middle tie-low tie-high : Span
below-all   = affordable 0 120 120 60 60
first-alone = affordable 0 120 120 60 61
middle      = affordable 0 120 120 60 90
tie-low     = affordable 0 120 120 60 120
tie-high    = affordable 0 120 120 60 121

at-the-edges : (below-all ≡ none) × (first-alone ≡ span 0 0 1) × (middle ≡ span 0 28 29) × (tie-low ≡ span 0 58 59) × (tie-high ≡ span 0 60 61)
at-the-edges = refl , refl , refl , refl , refl

-- The last two solutions have one price, 121: the end of the ones takes back what the last coin adds.
last-two : due 1 120 120 60 59 ≡ due 1 120 120 60 60
last-two = refl

-- Coins worth 5 cost 4 more each, and the last one, where the ones end, 3 more.
fives : (affordable 3 20 20 4 4 ≡ none) × (affordable 3 20 20 4 14 ≡ span 0 2 3) × (affordable 3 20 20 4 20 ≡ span 0 3 4)
      × (affordable 3 20 20 4 21 ≡ span 0 4 5)
fives = refl , refl , refl , refl

------------------------------------------------------------------------
-- The span doesn't say that the search has ended

-- `change 4 2 1` has one solution, (2 , 1), and a budget of 2 pays for it. The search still ends in a cut.
all-there-and-cut : (result tied 4 2 1 2 ≡ outcome ((2 , 1) ∷ []) cut) × (result tied 4 2 1 3 ≡ outcome ((2 , 1) ∷ []) exhausted)
all-there-and-cut = change-interval 4 2 1 2 , change-interval 4 2 1 3

-- So no rule finds the status in the target, the bounds and the affordable solutions, with their count. The rule isn't given
-- the fuel: with it, `change-ends` is such a rule.
no-rule : (rule : (t b c : Nat) → Span → Status)
        → ((t b c fuel : Nat) → rule t b c (affordable 0 t b c fuel) ≡ status (result tied t b c fuel)) → ⊥
no-rule rule h = cut-exhausted (trans (sym (trans (h 4 2 1 2) (change-ends 4 2 1 2))) (trans (h 4 2 1 3) (change-ends 4 2 1 3)))
  where
  cut-exhausted : cut ≡ exhausted → ⊥
  cut-exhausted ()

-- Nor does an empty span, though 5 has no solution at any fuel. That shows impossibility alone: the first search was cut, and
-- the second has ended.
none-and-cut : (result tied 5 2 1 2 ≡ outcome [] cut) × (result tied 5 2 1 3 ≡ outcome [] exhausted)
none-and-cut = change-interval 5 2 1 2 , change-interval 5 2 1 3
