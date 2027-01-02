{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Rounds where

open import Kics.Base
open import Kics.Bag using (subst ; sym)
open import Kics.Runtime using (_≤_ ; ≤-suc)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter using (one-waits)
open import CA38M.Zeros using (Zeros ; instead ; one-left)
open import CA39M.Continue using (yes)

-- Before the next round a limit of one can yield at most two answers.
Small : List Nat → Set
Small [] = ⊤
Small (0 ∷ ns) = Small ns
Small (1 ∷ ns) = Small ns
Small (suc (suc _) ∷ ns) = ⊥

room : List Nat → Nat
room [] = 0
room (0 ∷ ns) = suc (room ns)
room (suc _ ∷ ns) = suc (suc (room ns))

flag : Nat → Nat
flag zero = 0
flag (suc w) = 1

space : Places → Nat
space (places ns w) = flag w + room ns

-- Once a new round begins, every limit is zero.
opened : (w : Nat) (ns : List Nat) → Zeros ns → Zeros (opening w ns)
opened zero ns h = h
opened (suc w) ns h = opened w (0 ∷ 0 ∷ ns) h

Choice : Places → Trace → Set
Choice P bs = Run P bs one-left ⊎ (suc (yes bs) ≤ space P)

step : (P Q : Places) (b : Bool) (bs : Trace) → Q ∈ moves P b →
       (suc (yes bs) ≤ space Q → suc (yes (b ∷ bs)) ≤ space P) →
       Choice Q bs → Choice P (b ∷ bs)
step P Q b bs i f (inl r) = inl (Q , i , r)
step P Q b bs i f (inr h) = inr (f h)

-- Either a later round lets us replace the ending by one remaining
-- subtree, or the first round has to accommodate all the observed answers.
bounded : (bs : Trace) (ns : List Nat) (w : Nat) → Small ns → Run (places ns w) bs one-waits → Choice (places ns w) bs
bounded [] ns w h e = inr (subst (λ P → 1 ≤ space P) (sym e) tt)
bounded (b ∷ bs) [] zero h (_ , () , _)
bounded (true ∷ bs) [] (suc w) h (_ , () , _)
bounded (false ∷ bs) [] (suc w) h (_ , inr () , _)
bounded (false ∷ bs) [] (suc w) h (_ , inl refl , r) with instead bs (opening w (0 ∷ 0 ∷ [])) 0 (opened w (0 ∷ 0 ∷ []) tt) r
... | inl s = inl (_ , inl refl , s)
... | inr (() , _)
bounded (b ∷ bs) (suc (suc _) ∷ ns) w () r
bounded (true ∷ bs) (0 ∷ ns) zero h (_ , inl refl , r) =
  step (places (0 ∷ ns) zero) (places ns zero) true bs (inl refl) (λ p → p) (bounded bs ns zero h r)
bounded (true ∷ bs) (0 ∷ ns) zero h (_ , inr () , _)
bounded (false ∷ bs) (0 ∷ ns) zero h (_ , inl refl , r) =
  step (places (0 ∷ ns) zero) (places ns zero) false bs (inl refl) (λ p → ≤-suc (suc (yes bs)) (room ns) (p)) (bounded bs ns zero h r)
bounded (false ∷ bs) (0 ∷ ns) zero h (_ , inr (inl refl) , r) =
  step (places (0 ∷ ns) zero) (places (0 ∷ ns) zero) false bs (inr (inl refl)) (λ p → p) (bounded bs (0 ∷ ns) zero h r)
bounded (false ∷ bs) (0 ∷ ns) zero h (_ , inr (inr (inl refl)) , r) =
  step (places (0 ∷ ns) zero) (places ns (suc zero)) false bs (inr (inr (inl refl))) (λ p → p) (bounded bs ns (suc zero) h r)
bounded (false ∷ bs) (0 ∷ ns) zero h (_ , inr (inr (inr ())) , _)
bounded (true ∷ bs) (0 ∷ ns) (suc w) h (_ , inl refl , r) =
  step (places (0 ∷ ns) (suc w)) (places ns (suc w)) true bs (inl refl) (λ p → p) (bounded bs ns (suc w) h r)
bounded (true ∷ bs) (0 ∷ ns) (suc w) h (_ , inr () , _)
bounded (false ∷ bs) (0 ∷ ns) (suc w) h (_ , inl refl , r) =
  step (places (0 ∷ ns) (suc w)) (places ns (suc w)) false bs (inl refl) (λ p → ≤-suc (suc (yes bs)) (suc (room ns)) (p)) (bounded bs ns (suc w) h r)
bounded (false ∷ bs) (0 ∷ ns) (suc w) h (_ , inr (inl refl) , r) =
  step (places (0 ∷ ns) (suc w)) (places (0 ∷ ns) (suc w)) false bs (inr (inl refl)) (λ p → p) (bounded bs (0 ∷ ns) (suc w) h r)
bounded (false ∷ bs) (0 ∷ ns) (suc w) h (_ , inr (inr (inl refl)) , r) =
  step (places (0 ∷ ns) (suc w)) (places ns (suc (suc w))) false bs (inr (inr (inl refl))) (λ p → ≤-suc (suc (yes bs)) (suc (room ns)) (p)) (bounded bs ns (suc (suc w)) h r)
bounded (false ∷ bs) (0 ∷ ns) (suc w) h (_ , inr (inr (inr ())) , _)
bounded (true ∷ bs) (1 ∷ ns) zero h (_ , inl refl , r) =
  step (places (1 ∷ ns) zero) (places ns zero) true bs (inl refl) (λ p → ≤-suc (suc (yes bs)) (room ns) (p)) (bounded bs ns zero h r)
bounded (true ∷ bs) (1 ∷ ns) zero h (_ , inr () , _)
bounded (false ∷ bs) (1 ∷ ns) zero h (_ , inl refl , r) =
  step (places (1 ∷ ns) zero) (places ns zero) false bs (inl refl) (λ p → ≤-suc (suc (yes bs)) (suc (room ns)) (≤-suc (suc (yes bs)) (room ns) (p))) (bounded bs ns zero h r)
bounded (false ∷ bs) (1 ∷ ns) zero h (_ , inr (inl refl) , r) =
  step (places (1 ∷ ns) zero) (places (1 ∷ ns) zero) false bs (inr (inl refl)) (λ p → p) (bounded bs (1 ∷ ns) zero h r)
bounded (false ∷ bs) (1 ∷ ns) zero h (_ , inr (inr (inl refl)) , r) =
  step (places (1 ∷ ns) zero) (places (0 ∷ 0 ∷ ns) zero) false bs (inr (inr (inl refl))) (λ p → p) (bounded bs (0 ∷ 0 ∷ ns) zero h r)
bounded (false ∷ bs) (1 ∷ ns) zero h (_ , inr (inr (inr ())) , _)
bounded (true ∷ bs) (1 ∷ ns) (suc w) h (_ , inl refl , r) =
  step (places (1 ∷ ns) (suc w)) (places ns (suc w)) true bs (inl refl) (λ p → ≤-suc (suc (yes bs)) (suc (room ns)) (p)) (bounded bs ns (suc w) h r)
bounded (true ∷ bs) (1 ∷ ns) (suc w) h (_ , inr () , _)
bounded (false ∷ bs) (1 ∷ ns) (suc w) h (_ , inl refl , r) =
  step (places (1 ∷ ns) (suc w)) (places ns (suc w)) false bs (inl refl) (λ p → ≤-suc (suc (yes bs)) (suc (suc (room ns))) (≤-suc (suc (yes bs)) (suc (room ns)) (p))) (bounded bs ns (suc w) h r)
bounded (false ∷ bs) (1 ∷ ns) (suc w) h (_ , inr (inl refl) , r) =
  step (places (1 ∷ ns) (suc w)) (places (1 ∷ ns) (suc w)) false bs (inr (inl refl)) (λ p → p) (bounded bs (1 ∷ ns) (suc w) h r)
bounded (false ∷ bs) (1 ∷ ns) (suc w) h (_ , inr (inr (inl refl)) , r) =
  step (places (1 ∷ ns) (suc w)) (places (0 ∷ 0 ∷ ns) (suc w)) false bs (inr (inr (inl refl))) (λ p → p) (bounded bs (0 ∷ 0 ∷ ns) (suc w) h r)
bounded (false ∷ bs) (1 ∷ ns) (suc w) h (_ , inr (inr (inr ())) , _)
