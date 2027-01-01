{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, the bound, for every first limit and everything that can be seen.
--
--   `gap`         if the end can be later, it can come just three transitions later;
--   `gap-two`     if it can't be here, just two;
--   `gap-small`   and also two if the first limit is 0 or 1 and two transitions or more were seen;
--   `first-later` so the first end that is later is one, two or three transitions away.
module CA38M.Gap where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA11F.Machine using (length)
open import Agda.Builtin.Nat using (_<_)
open import CA19J.Runs using (≤-trans)
open import CA33M.Lengths using (is-below)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter
open import CA38M.Zeros using (one-left ; small-first)

------------------------------------------------------------------------
-- Among the places that are reached

-- Every search begins with no more than three transitions to do.
shorter : (first : Nat) (b : Bool) (bs : Trace) (Q : Places) → Q ∈ reached first b bs → 3 ≤ at-least Q → Σ Places λ Q′ → (Q′ ∈ reached first b bs) × Shorter Q (at-least Q′)
shorter first b bs Q i p = by (only-reached first b bs Q i)
  where
  Found = Σ Places λ Q′ → (Q′ ∈ reached first b bs) × Shorter Q (at-least Q′)
  found : (P : Places) → P ∈ first-moves first b → Better P bs Q → Found
  found P m (Q′ , (r , s)) = Q′ , (reached-if first b bs P Q′ m r , s)

  two-at-most : (ns : List Nat) → length ns ≤ 2 → places ns 0 ∈ first-moves first b → Run (places ns 0) bs Q → Found
  two-at-most ns q m r = two (change bs ns 0 Q r p)
    where
    two : Change ns 0 bs Q → Found
    two (here c)           = found (places ns 0) m c
    two (before v () c)
    two (takes-only d e h) = ⊥-elim (≤-trans 3 (at-least Q) 2 p (≤-trans (at-least Q) (length ns) 2 (no-more bs (length ns) d Q e h) q))

  one : one-waits ∈ first-moves first b → none-left ∈ first-moves first b → Run one-waits bs Q → Found
  one m m′ r = waits (change bs [] 1 Q r p)
    where
    waits : Change [] 1 bs Q → Found
    waits (here c)           = found one-waits m c
    waits (before zero e c)  = found none-left m′ c
    waits (before (suc v) () c)
    waits (takes-only d e h) = found none-left m′ (without-it bs d Q e h)

  on : (n : Nat) (c : Bool) → first ≡ n → b ≡ c → (P : Places) → P ∈ first-moves n c → P ∈ first-moves first b → none-left ∈ first-moves first b → Run P bs Q → Found
  on n       true  _ _ P (inl refl)       m m′ r = two-at-most [] tt m r
  on n       true  _ _ P (inr ())         m m′ r
  on zero    false _ _ P (inl refl)       m m′ r = two-at-most [] tt m r
  on zero    false _ _ P (inr (inl refl)) m m′ r = one m m′ r
  on zero    false _ _ P (inr (inr ()))   m m′ r
  on (suc n) false _ _ P (inl refl)       m m′ r = two-at-most [] tt m r
  on (suc n) false _ _ P (inr (inl refl)) m m′ r = two-at-most (n ∷ n ∷ []) tt m r
  on (suc n) false _ _ P (inr (inr ()))   m m′ r

  over : (n : Nat) (c : Bool) → none-left ∈ first-moves n c
  over n       true  = inl refl
  over zero    false = inl refl
  over (suc n) false = inl refl

  by : _ → Found
  by (P , (m , r)) = on first b refl refl P m m (over first b) r

private
  Near : (first : Nat) → Bool → Trace → (k : Nat) → Set
  Near first b bs k = Σ Places λ Q → (Q ∈ reached first b bs) × ((1 ≤ at-least Q) × (at-least Q ≤ k))

  three-or-more : (n : Nat) → (n ≤ 2) ⊎ (3 ≤ n)
  three-or-more zero                = inl tt
  three-or-more (suc zero)          = inl tt
  three-or-more (suc (suc zero))    = inl tt
  three-or-more (suc (suc (suc n))) = inr tt

  weaker : (first : Nat) (b : Bool) (bs : Trace) → Near first b bs 2 → Near first b bs 3
  weaker first b bs (Q , (i , (p , q))) = Q , (i , (p , ≤-trans (at-least Q) 2 3 q tt))

-- Down to two, or to one choice that waits and nothing else
near : (first : Nat) (b : Bool) (bs : Trace) (fuel : Nat) (Q : Places) → Q ∈ reached first b bs → 1 ≤ at-least Q → at-least Q ≤ fuel → Near first b bs 2 ⊎ (one-waits ∈ reached first b bs)
near first b bs zero       Q i p f = ⊥-elim (≤-trans 1 (at-least Q) 0 p f)
near first b bs (suc fuel) Q i p f = by (three-or-more (at-least Q))
  where
  on : _ → Near first b bs 2 ⊎ (one-waits ∈ reached first b bs)
  on (Q′ , (j , (l , inl e))) = inr (subst (_∈ reached first b bs) e i)
  on (Q′ , (j , (l , inr q))) = near first b bs fuel Q′ j q (≤-trans (suc (at-least Q′)) (at-least Q) (suc fuel) l f)
  by : _ → Near first b bs 2 ⊎ (one-waits ∈ reached first b bs)
  by (inl q) = inl (Q , (i , (p , q)))
  by (inr q) = on (shorter first b bs Q i q)

------------------------------------------------------------------------
-- For the ends

private
  -- Something is left at a place from which the end is later.
  later-place : (k r : Nat) → Closes k (suc r) → 1 ≤ k
  later-place (suc k) r c = tt

  closes-from : (k r : Nat) → 1 ≤ k → k ≤ suc r → Closes k (suc r)
  closes-from (suc k) r p q = q

  near-end : (first : Nat) (b : Bool) (bs : Trace) (r : Nat) → Near first b bs (suc r) → can-end first (b ∷ bs) (suc r) ≡ true
  near-end first b bs r (Q , (i , (p , q))) = left-if (suc r) (reached first b bs) Q i (closes-from (at-least Q) r p q)

  from-end : (first : Nat) (b : Bool) (bs : Trace) (r : Nat) → can-end first (b ∷ bs) (suc r) ≡ true → Near first b bs 2 ⊎ (one-waits ∈ reached first b bs)
  from-end first b bs r e = by (only-left (suc r) (reached first b bs) e)
    where
    by : _ → Near first b bs 2 ⊎ (one-waits ∈ reached first b bs)
    by (Q , (i , c)) = near first b bs (at-least Q) Q i (later-place (at-least Q) r c) (≤-refl (at-least Q))

gap : (first : Nat) (b : Bool) (bs : Trace) (r : Nat) → can-end first (b ∷ bs) (suc r) ≡ true → can-end first (b ∷ bs) 3 ≡ true
gap first b bs r e = by (from-end first b bs r e)
  where
  by : _ → can-end first (b ∷ bs) 3 ≡ true
  by (inl n) = near-end first b bs 2 (weaker first b bs n)
  by (inr i) = near-end first b bs 2 (one-waits , (i , (tt , tt)))

-- If one choice waits and nothing else is left, a search that failed there instead is over.
gap-two : (first : Nat) (b : Bool) (bs : Trace) (r : Nat) → can-end first (b ∷ bs) (suc r) ≡ true → can-end first (b ∷ bs) 0 ≡ false → can-end first (b ∷ bs) 2 ≡ true
gap-two first b bs r e n = by (from-end first b bs r e)
  where
  no : true ≡ false → ⊥
  no ()
  here-too : (k : Nat) (Q : Places) → Q ∈ reached first b bs → at-least Q ≡ k → suc k ≤ 3 → can-end first (b ∷ bs) 2 ≡ true
  here-too zero    Q i e q = ⊥-elim (no (trans (sym (left-if 0 (reached first b bs) Q i (subst (λ k → Closes k 0) (sym e) tt))) n))
  here-too (suc k) Q i e q = near-end first b bs 1 (Q , (i , (subst (1 ≤_) (sym e) tt , subst (_≤ 2) (sym e) q)))
  by : _ → can-end first (b ∷ bs) 2 ≡ true
  by (inl m) = near-end first b bs 1 m
  by (inr i) = on (shorter first b bs one-waits i tt)
    where
    on : _ → can-end first (b ∷ bs) 2 ≡ true
    on (Q , (j , (l , _))) = here-too (at-least Q) Q j refl l

gap-small : (first : Nat) → first ≤ 1 → (b c : Bool) (bs : Trace) (r : Nat) → can-end first (b ∷ c ∷ bs) (suc r) ≡ true → can-end first (b ∷ c ∷ bs) 2 ≡ true
gap-small first s b c bs r e = by (from-end first b (c ∷ bs) r e)
  where
  by : _ → can-end first (b ∷ c ∷ bs) 2 ≡ true
  by (inl m) = near-end first b (c ∷ bs) 1 m
  by (inr i) = near-end first b (c ∷ bs) 1 (one-left , (small-first first s b c bs i , (tt , tt)))

-- So with the first limit 1 it is two everywhere.
gap-one : (b : Bool) (bs : Trace) (r : Nat) → can-end 1 (b ∷ bs) (suc r) ≡ true → can-end 1 (b ∷ bs) 2 ≡ true
gap-one b     (c ∷ bs) r e = gap-small 1 tt b c bs r e
gap-one false []       r e = refl
gap-one true  []       r ()

-- What `possible` says
first-later : (first : Nat) (b : Bool) (bs : Trace) (h : Bool) (m : Nat) → possible first b bs ≡ ends h (just m) → m ≤ 3
first-later first b bs h m e = is-below-four (trans (sym (cong (λ E → is-left E 3) e)) (gap first b bs m (trans (cong (λ E → is-left E (suc m)) e) (below-next m))))
  where
  below-next : (m : Nat) → (m < suc (suc m)) ≡ true
  below-next zero    = refl
  below-next (suc m) = below-next m
  is-below-four : (m < 4) ≡ true → m ≤ 3
  is-below-four e = is-below m 4 e
