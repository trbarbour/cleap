{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: why a request is said or not said. A branch without v asks for nothing. A branch with
-- nothing but v asks for what no answer can give. Between them, branches may want different depths.
module CA36C.Verdict where

open import Kics.Base
open import CA31A.Stock using (Answer)
open import CA35C.Asked
open import CA36C.Kept
open import CA36C.Presets

data Verdict (l : Answers) (b : Nat) (w : Which) (v : Nat) : Set where
  -- v is in no branch: nothing to say, and no answer is needed
  needless      : In-all (Vacuous l w v) l b w → Verdict l b w v
  -- a branch offers nothing but v: no answer empties a draw
  contradictory : In-some (Impossible l w v) l b w → ((p : Nat × Answer) → Separates l w v b p) → Verdict l b w v
  -- this answer says it in every branch, and v is in some branch
  said          : (p : Nat × Answer) → Expresses l w v b p → In-some (λ m → Vacuous l w v m → ⊥) l b w → Verdict l b w v
  -- every branch could do without v, but no one answer fits them all
  apart         : In-all (λ m → Impossible l w v m → ⊥) l b w → ((p : Nat × Answer) → Separates l w v b p) → Verdict l b w v

private
  other-way : {P : Set} → P ⊎ (P → ⊥) → (P → ⊥) ⊎ P
  other-way (inl p) = inr p
  other-way (inr n) = inl n

verdict : (l : Answers) (b : Nat) (w : Which) (v : Nat) → Verdict l b w v
verdict l b w v = by (all-branches (λ m → either (same-maybe? (drop v (left-by l w m)) (just (left-by l w m)))) l b w)
                     (all-branches (λ m → other-way (either (same-maybe? (drop v (left-by l w m)) nothing))) l b w)
                     (decide l b w v)
  where
  by : In-all (Vacuous l w v) l b w ⊎ In-some (λ m → Vacuous l w v m → ⊥) l b w
     → In-all (λ m → Impossible l w v m → ⊥) l b w ⊎ In-some (Impossible l w v) l b w
     → Σ (Nat × Answer) (Expresses l w v b) ⊎ ((p : Nat × Answer) → Separates l w v b p) → Verdict l b w v
  by (inl n) _       _             = needless n
  by (inr _) (inr c) _             = contradictory c (empties l b w v c)
  by (inr s) (inl _) (inl (p , e)) = said p e s
  by (inr _) (inl f) (inr a)       = apart f a

-- For tables: what kind it is, with the answer if there is one
data Kind : Set where
  none-needed one-is-empty differ : Kind
  answer : Nat → Answer → Kind

kind : {l : Answers} {b : Nat} {w : Which} {v : Nat} → Verdict l b w v → Kind
kind (needless _)        = none-needed
kind (contradictory _ _) = one-is-empty
kind (said (k , a) _ _)  = answer k a
kind (apart _ _)         = differ
