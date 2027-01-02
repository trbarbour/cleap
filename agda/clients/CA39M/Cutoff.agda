{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Cutoff where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA11F.Machine using (length)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter using (one-waits)
open import CA38M.Zeros using (one-left)
open import CA39M.First using (reduce ; never)
open import CA39M.Rounds using (bounded)
open import CA39M.Continue using (Near ; continue)
open import CA39M.Ten using (ten)

-- With first limit two, at ten or more transitions every gap is at most two.
cutoff : (b : Bool) (bs : Trace) → 9 ≤ length bs →
         can-end 2 (b ∷ bs) 3 ≡ true → can-end 2 (b ∷ bs) 2 ≡ true
cutoff b bs l = reduce 2 b bs bring
  where
  by : (a : Bool) (P : Places) → P ∈ first-moves 2 a → Run P bs one-waits → Near (reached 2 a bs)
  by true P (inl refl) r = ⊥-elim (never bs r)
  by true P (inr ()) r
  by false P (inl refl) r = ⊥-elim (never bs r)
  by false P (inr (inr ())) r
  by false P (inr (inl refl)) r with bounded bs (1 ∷ 1 ∷ []) 0 tt r
  ... | inl s = one-left , reached-if 2 false bs P one-left (inr (inl refl)) s , tt , tt
  ... | inr h = continue 9 3 (first-moves 2 false) bs l h ten
    (reached-if 2 false bs P one-waits (inr (inl refl)) r)

  bring : one-waits ∈ reached 2 b bs → Near (reached 2 b bs)
  bring m with only-reached 2 b bs one-waits m
  ... | P , i , r = by b P i r
