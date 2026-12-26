{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G, what a block costs before its first solution. The solver's own step is
-- CA13H's `meet`, which goes down through the unknowns. `dives` counts its calls. The bound
-- has the number of conditions and of unknowns in it, and no number of rows. A block
-- without a solution costs that much and nothing more: no valuation is made.
module CA23G.Cost where

open import Kics.Base
open import Kics.Runtime using (Decisions ; _≤_ ; ≤-refl ; ≤-suc)
open import CA13H.Language using (Problem)
open import CA13H.Store
open import CA14C.Program using (Guards)
open import CA15A.Translate using (part ; and-also ; problem ; Part ; sure ; never)
import CA15A.Translate as T
open import CA15A.Solve using (store)
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA23G.Reader

------------------------------------------------------------------------
-- The calls of `meet`, clause by clause

meets     : (n : Nat) → Store n → Form n → Form n → Nat
meets-top : (n : Nat) → Store n → Maybe (Form n) → Bool ⊎ Form n → Bool ⊎ Form n → Nat
meets zero    σ       f g = 1
meets (suc n) (σ , d) f g = suc (meets-top n σ d (top n f) (top n g))
meets-top n σ (just h) f       g       = meets n σ (lower n h f) (lower n h g)
meets-top n σ nothing  (inr f) (inr g) = meets n σ f g
meets-top n σ nothing  (inr f) (inl q) = 0
meets-top n σ nothing  (inl p) g       = 0

-- For all constraints, up to the first contradiction
dives      : (n : Nat) → Store n → Problem n → Nat
dives-rest : (n : Nat) → Maybe (Store n) → Problem n → Nat
dives n σ []       = 0
dives n σ (c ∷ cs) = meets n σ (fst (sides c)) (snd (sides c)) + dives-rest n (tell n σ c) cs
dives-rest n nothing  cs = 0
dives-rest n (just τ) cs = dives n τ cs

problem-dives : (n : Nat) → Maybe (Problem n) → Nat
problem-dives n nothing   = 0
problem-dives n (just cs) = dives n (start n) cs

solver-dives : (n : Nat) → Guards n → Nat
solver-dives n gs = problem-dives n (problem n gs)

------------------------------------------------------------------------
-- The bound

times : Nat → Nat → Nat
times zero    m = 0
times (suc k) m = m + times k m

private
  more-left : (k a b : Nat) → a ≤ b → a ≤ k + b
  more-left zero    a b p = p
  more-left (suc k) a b p = ≤-suc a (k + b) (more-left k a b p)

  both-≤ : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  both-≤ zero    b       c d p q = more-left b c d q
  both-≤ (suc a) (suc b) c d p q = both-≤ a b c d p q

  ≤-then : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-then zero    b       c       p q = tt
  ≤-then (suc a) (suc b) (suc c) p q = ≤-then a b c p q

meets-few : (n : Nat) (σ : Store n) (f g : Form n) → meets n σ f g ≤ suc n
meets-few zero    σ       f g = tt
meets-few (suc n) (σ , d) f g = by d (top n f) (top n g)
  where
  by : (d : Maybe (Form n)) (f g : Bool ⊎ Form n) → meets-top n σ d f g ≤ suc n
  by (just h) f       g       = meets-few n σ (lower n h f) (lower n h g)
  by nothing  (inr f) (inr g) = meets-few n σ f g
  by nothing  (inr f) (inl q) = tt
  by nothing  (inl p) g       = tt

dives-few : (n : Nat) (σ : Store n) (cs : Problem n) → dives n σ cs ≤ times (length cs) (suc n)
dives-few n σ []       = tt
dives-few n σ (c ∷ cs) = both-≤ (meets n σ (fst (sides c)) (snd (sides c))) (suc n) (dives-rest n (tell n σ c) cs) (times (length cs) (suc n)) (meets-few n σ (fst (sides c)) (snd (sides c))) (rest (tell n σ c))
  where
  rest : (r : Maybe (Store n)) → dives-rest n r cs ≤ times (length cs) (suc n)
  rest nothing  = tt
  rest (just τ) = dives-few n τ cs

-- A condition on two constants gives no constraint.
Shorter : {n : Nat} → Maybe (Problem n) → Nat → Set
Shorter nothing   k = ⊤
Shorter (just cs) k = length cs ≤ k

shorter : (n : Nat) (gs : Guards n) → Shorter (problem n gs) (length gs)
shorter n []       = tt
shorter n (g ∷ gs) = by (part n g) (problem n gs) (shorter n gs)
  where
  by : (p : Part n) (r : Maybe (Problem n)) → Shorter r (length gs) → Shorter (and-also p r) (suc (length gs))
  by sure       nothing   h = tt
  by sure       (just cs) h = ≤-suc (length cs) (length gs) h
  by never      r         h = tt
  by (T.told c) nothing   h = tt
  by (T.told c) (just cs) h = h

private
  times-more : (a b m : Nat) → a ≤ b → times a m ≤ times b m
  times-more zero    b       m p = tt
  times-more (suc a) (suc b) m p = both-≤ m m (times a m) (times b m) (≤-refl m) (times-more a b m p)

-- For any conditions, whether there is a solution or not
solver-few : (n : Nat) (gs : Guards n) → solver-dives n gs ≤ times (length gs) (suc n)
solver-few n gs = by (problem n gs) (shorter n gs)
  where
  by : (r : Maybe (Problem n)) → Shorter r (length gs) → problem-dives n r ≤ times (length gs) (suc n)
  by nothing   h = tt
  by (just cs) h = ≤-then (dives n (start n) cs) (times (length cs) (suc n)) (times (length gs) (suc n)) (dives-few n (start n) cs) (times-more (length cs) (length gs) (suc n) h)

-- A block without a solution hands over to the blocks behind it.
refuted : {A : Set} (f : Nat) (δ : Decisions) (β : Branch A) (βs : List (Branch A)) → opened f δ β nothing βs ≡ seek f δ βs
refuted f δ β βs = refl
