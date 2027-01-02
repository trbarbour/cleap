{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Early where

open import Kics.Base
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-suc ; ≤-refl)
open import CA11F.Machine using (length)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter using (one-waits)
open import CA39M.Spare using (Last ; spare)

-- d places at limits at least n. Each opening adds one place
-- and can reduce the common lower bound by at most one.
budget : Nat → Nat → Nat
budget zero d = suc d
budget (suc n) d = suc (suc (budget n d))

more : (n d : Nat) → budget n (suc d) ≡ suc (budget n d)
more zero d = refl
more (suc n) d = cong (λ k → suc (suc k)) (more n d)

Above : Nat → List Nat → Set
Above n [] = ⊤
Above n (m ∷ ns) = (n ≤ m) × Above n ns

lower : (n : Nat) (ns : List Nat) → Above (suc n) ns → Above n ns
lower n [] h = tt
lower n (suc m ∷ ns) (p , h) = ≤-suc n m p , lower n ns h

prefix : (P Q : Places) (b : Bool) (bs : Trace) → Q ∈ moves P b → Last Q bs → Last P (b ∷ bs)
prefix P Q b bs i (z , r) = z , Q , i , r

split-bound : (n d t : Nat) → suc t ≤ budget (suc n) d → t ≤ budget n (suc d)
split-bound n d t h = subst (t ≤_) (sym (more n d)) h

taken : (n d t : Nat) → suc t ≤ budget n (suc d) → t ≤ budget n d
taken n d t h = subst (suc t ≤_) (more n d) h

early : (bs : Trace) (n : Nat) (ns : List Nat) → Above n ns → Run (places ns 0) bs one-waits →
        length bs ≤ budget n (length ns) → Last (places ns 0) bs
early [] n ns h () l
early (b ∷ bs) n [] h (_ , () , _) l
early (true ∷ bs) n (m ∷ ns) (p , h) (_ , inl refl , r) l =
  prefix (places (m ∷ ns) 0) (places ns 0) true bs (inl refl)
    (early bs n ns h r (taken n (length ns) (length bs) l))
early (true ∷ bs) n (m ∷ ns) h (_ , inr () , _) l
early (false ∷ bs) n (0 ∷ ns) (p , h) (_ , inl refl , r) l =
  prefix (places (0 ∷ ns) 0) (places ns 0) false bs (inl refl)
    (early bs n ns h r (taken n (length ns) (length bs) l))
early (false ∷ bs) n (0 ∷ ns) (p , h) (_ , inr (inl refl) , r) l =
  prefix (places (0 ∷ ns) 0) (places (0 ∷ ns) 0) false bs (inr (inl refl))
    (early bs n (0 ∷ ns) (p , h) r (subst (length bs ≤_) (sym (more n (length ns))) (≤-suc (length bs) (budget n (length ns)) (taken n (length ns) (length bs) l))))
early (false ∷ bs) n (0 ∷ ns) (p , h) (_ , inr (inr (inr ())) , _) l
early (false ∷ bs) n ((suc m) ∷ ns) (p , h) (_ , inl refl , r) l =
  prefix (places ((suc m) ∷ ns) 0) (places ns 0) false bs (inl refl)
    (early bs n ns h r (taken n (length ns) (length bs) l))
early (false ∷ bs) n ((suc m) ∷ ns) (p , h) (_ , inr (inl refl) , r) l =
  prefix (places ((suc m) ∷ ns) 0) (places ((suc m) ∷ ns) 0) false bs (inr (inl refl))
    (early bs n ((suc m) ∷ ns) (p , h) r (subst (length bs ≤_) (sym (more n (length ns))) (≤-suc (length bs) (budget n (length ns)) (taken n (length ns) (length bs) l))))
early (false ∷ bs) n ((suc m) ∷ ns) (p , h) (_ , inr (inr (inr ())) , _) l
early (false ∷ bs) zero (0 ∷ ns) h (_ , inr (inr (inl refl)) , r) l =
  prefix (places (0 ∷ ns) 0) (places (0 ∷ ns) 0) false bs (inr (inl refl)) (spare bs 0 ns r l)
early (false ∷ bs) zero (suc m ∷ ns) (p , h) (_ , inr (inr (inl refl)) , r) l =
  prefix (places (suc m ∷ ns) 0) (places (m ∷ m ∷ ns) 0) false bs (inr (inr (inl refl)))
    (early bs 0 (m ∷ m ∷ ns) (tt , tt , h) r (≤-suc (length bs) (suc (suc (length ns))) (≤-suc (length bs) (suc (length ns)) l)))
early (false ∷ bs) (suc n) (suc m ∷ ns) (p , h) (_ , inr (inr (inl refl)) , r) l =
  prefix (places (suc m ∷ ns) 0) (places (m ∷ m ∷ ns) 0) false bs (inr (inr (inl refl)))
    (early bs n (m ∷ m ∷ ns) (p , p , lower n ns h) r (split-bound n (suc (length ns)) (length bs) l))
