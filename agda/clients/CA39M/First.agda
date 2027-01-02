{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.First where

open import Kics.Base
open import Kics.Bag using (cong ; sym ; trans)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA11F.Machine using (length)
open import CA19J.Runs using (+-zero ; +-suc)
open import CA35M.Traces using (Trace)
open import CA35M.Last using (silent)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter using (one-waits)
open import CA38M.Gap using (near)
open import CA38M.Tight using (three-away ; answers ; tight)
open import CA38M.Kind using (kind-of ; both)
open import CA39M.Continue using (Near)
open import CA39M.Early using (early ; budget)

-- CA38M.Gap's private conversions, specialised to the two endpoints.
module _ (f : Nat) (b : Bool) (bs : Trace) where
  private
    later : (k : Nat) → Closes k 3 → 1 ≤ k
    later (suc k) h = tt

    closes : (k : Nat) → 1 ≤ k → k ≤ 2 → Closes k 2
    closes (suc k) h l = l

  reduce : (one-waits ∈ reached f b bs → Near (reached f b bs)) →
           can-end f (b ∷ bs) 3 ≡ true → can-end f (b ∷ bs) 2 ≡ true
  reduce h e with only-left 3 (reached f b bs) e
  ... | Q , i , c = finish (near f b bs (at-least Q) Q i (later (at-least Q) c) (≤-refl (at-least Q)))
    where
    finish : Near (reached f b bs) ⊎ (one-waits ∈ reached f b bs) → can-end f (b ∷ bs) 2 ≡ true
    finish (inl (P , m , p , q)) = left-if 2 (reached f b bs) P m (closes (at-least P) p q)
    finish (inr j) with h j
    ... | P , m , p , q = left-if 2 (reached f b bs) P m (closes (at-least P) p q)

never : (bs : Trace) → Run none-left bs one-waits → ⊥
never [] ()
never (b ∷ bs) (_ , () , _)

-- Counting the initial transition as well, the hypothesis is at most 2F+2.
before : (n : Nat) (b : Bool) (bs : Trace) → length bs ≤ budget n 2 →
         can-end (suc n) (b ∷ bs) 3 ≡ true → can-end (suc n) (b ∷ bs) 2 ≡ true
before n b bs l = reduce (suc n) b bs bring
  where
  by : (a : Bool) (P : Places) → P ∈ first-moves (suc n) a → Run P bs one-waits → Near (reached (suc n) a bs)
  by true P (inl refl) r = ⊥-elim (never bs r)
  by true P (inr ()) r
  by false P (inl refl) r = ⊥-elim (never bs r)
  by false P (inr (inr ())) r
  by false P (inr (inl refl)) r with early bs n (n ∷ n ∷ []) (≤-refl n , ≤-refl n , tt) r l
  ... | z , s = places (z ∷ []) 0 , reached-if (suc n) false bs P (places (z ∷ []) 0) (inr (inl refl)) s , tt , tt

  bring : one-waits ∈ reached (suc n) b bs → Near (reached (suc n) b bs)
  bring m with only-reached (suc n) b bs one-waits m
  ... | P , i , r = by b P i r

-- The bound is attained, using the landed witness with no initial decisions.
attained : (f : Nat) → (length (three-away f) ≡ suc (budget (suc f) 2)) ×
           (kind-of (suc (suc f)) false (three-away f) ≡ both 3)
attained f = len f , tight f
  where
  prefix-length : (n : Nat) (bs : Trace) → length (silent n ++ bs) ≡ n + length bs
  prefix-length zero bs = refl
  prefix-length (suc n) bs = cong suc (prefix-length n bs)
  answer-length : (n : Nat) → length (answers n) ≡ n
  answer-length zero = refl
  answer-length (suc n) = cong suc (answer-length n)
  twice : (k : Nat) → k + suc (suc (suc (suc (suc k)))) ≡ budget (suc k) 2
  twice zero = refl
  twice (suc k) = cong suc (trans (+-suc k (suc (suc (suc (suc (suc k)))))) (cong suc (twice k)))
  len : (k : Nat) → length (three-away k) ≡ suc (budget (suc k) 2)
  len k = trans (prefix-length (suc k) (false ∷ true ∷ false ∷ answers (suc (suc k))))
    (cong suc (trans (cong (λ m → k + suc (suc (suc (suc (suc m))))) (answer-length k)) (twice k)))
