{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14D, the controls: each shape of the answer, the edges, a scan that stops too early, and
-- searches that are cut although nothing is missing.
module CA14D.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (outcome; Status; exhausted; cut; status; _≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA12D.Numbers
open import CA12D.Replay using (finished)
open import CA14D.Model
open import CA14D.Solver
open import CA14D.Agreement

-- Two coins of each kind, for 2. The middle payment costs one unit more than the two ends.
gap : (reference 2 2 2 2 ≡ outcome [] cut)
    × (reference 2 2 2 3 ≡ outcome ((2 , 0) ∷ (0 , 2) ∷ []) cut)
    × (reference 2 2 2 4 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []) exhausted)
gap = refl , refl , refl

gap-shapes : (affordable 2 2 2 2 ≡ none) × (affordable 2 2 2 3 ≡ ends 2) × (affordable 2 2 2 4 ≡ span 0 2)
gap-shapes = refl , refl , refl

------------------------------------------------------------------------
-- A scan by increasing y that stops at the first payment it can't afford

scan : (t b c fuel first n : Nat) → List Payment
scan t b c fuel first zero    = []
scan t b c fuel first (suc n) = if (leq (price t b c first) (t + fuel)) (pay t first ∷ scan t b c fuel (suc first) n) []

-- It finds (2 , 0) and never reaches (0 , 2).
stops-early : scan 2 2 2 3 0 3 ≡ (2 , 0) ∷ []
stops-early = refl

-- No interval is right there, wherever it begins and ends.
no-interval : (first last : Nat) → ((y : Nat) → In (span first last) y → Affordable 2 2 2 3 y)
            → ((y : Nat) → Affordable 2 2 2 3 y → In (span first last) y) → ⊥
no-interval first last f g = snd (f 1 (≤-trans first 0 1 (fst (g 0 ((tt , tt , tt) , tt))) tt , ≤-trans 1 2 last tt (snd (g 2 ((tt , tt , tt) , tt)))))

------------------------------------------------------------------------
-- Different bounds: one end, the other, or none among the payments

only-last : (affordable 3 1 5 3 ≡ none) × (affordable 3 1 5 4 ≡ one 3) × (affordable 3 1 5 5 ≡ span 2 3)
only-last = refl , refl , refl

only-first : (affordable 3 5 1 3 ≡ none) × (affordable 3 5 1 4 ≡ one 0) × (affordable 3 5 1 5 ≡ span 0 1)
only-first = refl , refl , refl

-- Without an end all payments have one price.
no-end-there : (affordable 5 3 3 2 ≡ none) × (affordable 5 3 3 3 ≡ span 2 3)
no-end-there = refl , refl

one-inside : affordable 4 2 2 2 ≡ one 2
one-inside = refl

------------------------------------------------------------------------
-- Zero, and ends that meet

-- For t = 0 both ends are one payment, and it counts once.
nothing-to-pay : (affordable 0 2 1 2 ≡ none) × (affordable 0 2 1 3 ≡ one 0) × (affordable 0 2 1 9 ≡ one 0) × (count (affordable 0 2 1 4) ≡ 1)
nothing-to-pay = refl , refl , refl , refl

no-coins : reference 0 0 0 0 ≡ outcome ((0 , 0) ∷ []) exhausted
no-coins = refl

-- For t = 1 the ends are neighbours, so they are a span.
neighbours : affordable 1 1 1 2 ≡ span 0 1
neighbours = refl

zero-bounds : (affordable 2 0 3 2 ≡ one 2) × (affordable 2 3 0 2 ≡ one 0) × (affordable 2 0 0 9 ≡ none)
zero-bounds = refl , refl , refl

------------------------------------------------------------------------
-- An impossible total: nothing at any fuel, which says nothing about the end of the search

no-members : (a : Answer) → Proper a → ((y : Nat) → In a y → ⊥) → a ≡ none
no-members none         p h = refl
no-members (one y)      p h = ⊥-elim (h y refl)
no-members (span a z)   p h = ⊥-elim (h z (≤-trans a (suc a) z (≤-suc a a (≤-refl a)) p , ≤-refl z))
no-members (ends z)     p h = ⊥-elim (h 0 (inl refl))

impossible : (t b c fuel : Nat) → suc (b + c) ≤ t → affordable t b c fuel ≡ none
impossible t b c fuel p = no-members (affordable t b c fuel) (Right.proper r) λ y i → let k , _ , f = fst (Right.sound r y i) in
  not-above (b + c) (≤-trans (suc (b + c)) t (b + c) p (≤-trans t (b + y) (b + c) f (+-mono b b y c (≤-refl b) k)))
  where r = affordable-right t b c fuel

impossible-cut : (t b c fuel : Nat) → suc (b + c) ≤ t → suc fuel ≤ b + c → reference t b c fuel ≡ outcome [] cut
impossible-cut t b c fuel p q = trans (same-outcome t b c fuel) (trans (cong (λ a → outcome (expand t a) _) (impossible t b c fuel p))
  (cong (λ d → outcome [] (finished d)) (leq-no (b + c) fuel q)))

-- The same target, bounds and answer, and two statuses.
all-there-and-cut : (reference 4 2 2 2 ≡ outcome ((2 , 2) ∷ []) cut) × (reference 4 2 2 4 ≡ outcome ((2 , 2) ∷ []) exhausted)
all-there-and-cut = refl , refl

-- So the status needs the fuel. With the fuel, `reference-ends` is the rule.
needs-the-fuel : (rule : (t b c : Nat) → Answer → Status)
               → ((t b c fuel : Nat) → rule t b c (affordable t b c fuel) ≡ status (reference t b c fuel)) → ⊥
needs-the-fuel rule h = differ (trans (sym (h 4 2 2 2)) (h 4 2 2 4))
  where
  differ : cut ≡ exhausted → ⊥
  differ ()
