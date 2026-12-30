{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B, what runs: CA15E's pruned search with a second reason to skip. After the solver has looked
-- at a branch and left it open, `dead` is asked about what is known there. If it says yes, the subtree goes
-- into the report like one that the solver refutes. If it says no, the search goes on as before.
--
-- What is known is the decisions, and on request also the bits that the solver's store has settled.
module CA36B.Walk where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (Store; Form)
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA18B.Hints using (size; key)
open import CA20F.Judge using (settle)

------------------------------------------------------------------------
-- 1. What is known

with-form : {n : Nat} → Maybe (Form n) → ID → Decisions → Decisions
with-form (just (b , nothing)) i δ = (i , b) ∷ δ
with-form (just (_ , just _))  i δ = δ
with-form nothing              i δ = δ

settled-bits : (n : Nat) → (Var n → ID) → Store n → Decisions → Decisions
settled-bits zero    key σ       δ = δ
settled-bits (suc n) key (σ , d) δ = with-form d (key (inl tt)) (settled-bits n (λ x → key (inr x)) σ δ)

facts : Bool → (n : Nat) → (Var n → ID) → Store n → Decisions → Decisions
facts true  n key σ δ = settled-bits n key σ δ
facts false n key σ δ = δ

-- The decisions that were there before the search, for the solver
bits-given : {n : Nat} → (Var n → ID) → Decisions → List (Var n) → Problem n
bits-given key δ []       = []
bits-given key δ (x ∷ xs) = given (decided (key x) δ) (bits-given key δ xs)
  where
  given : Maybe Bool → Problem _ → Problem _
  given nothing  cs = cs
  given (just b) cs = x is b ∷ cs

------------------------------------------------------------------------
-- 2. The report. One constructor, so the compiled program makes it once (CA22O).

record Counts : Set where
  constructor counts
  field
    touched  : Nat   -- nodes that were visited
    asked    : Nat   -- how often `dead` was asked
    excluded : Nat   -- how often it said yes
    refused  : Nat   -- how often the solver refuted a branch
open Counts public

data Made (n : Nat) (A : Set) : Set where
  made : List A → Status → List (Skip n A) → (touched asked excluded refused : Nat) → Made n A

report-of : {n : Nat} {A : Set} → Made n A → Report n A
report-of (made xs w us t a x r) = report xs w us t 0

counts-of : {n : Nat} {A : Set} → Made n A → Counts
counts-of (made xs w us t a x r) = counts t a x r

two : {n : Nat} {A : Set} → Made n A → Made n A → Made n A
two (made xs w us t a x r) (made ys w′ us′ t′ a′ x′ r′) = made (xs ++ ys) (both w w′) (us ++ us′) (t + t′) (a + a′) (x + x′) (r + r′)

one-visit one-asked : {n : Nat} {A : Set} → Made n A → Made n A
one-visit (made xs w us t a x r) = made xs w us (suc t) a x r
one-asked (made xs w us t a x r) = made xs w us t (suc a) x r

------------------------------------------------------------------------
-- 3. The search. `k` is the solver's budget.

module Search (n : Nat) (key : Var n → ID) (k : Nat) (with-store : Bool) (dead : Decisions → Bool) {A : Set} where

  walk  : Nat → Decisions → Known n → Hinted n A → Made n A
  walkC : Maybe Bool → Nat → Decisions → Known n → ID → Hinted n A → Hinted n A → Made n A
  walkE : Checked n → Nat → Decisions → Hinted n A → Made n A
  walkD : Bool → Nat → Decisions → Known n → Hinted n A → Made n A
  walk m δ s (ret v)        = made (v ∷ []) exhausted [] 1 0 0 0
  walk m δ s (choice i l r) = one-visit (walkC (decided i δ) m δ s i l r)
  walk m δ s fail           = made [] exhausted [] 1 0 0 0
  walk m δ s (under cs h)   = walkE (check n k s cs) m δ h
  walkC (just false) m       δ s i l r = walk m δ s l
  walkC (just true)  m       δ s i l r = walk m δ s r
  walkC nothing      zero    δ s i l r = made [] cut [] 0 0 0 0
  walkC nothing      (suc m) δ s i l r = two
    (walkE (check n k s (told n key k {A} i false)) m ((i , false) ∷ δ) l)
    (walkE (check n k s (told n key k {A} i true))  m ((i , true) ∷ δ) r)
  walkE refuted     m δ h = made [] exhausted (skip m δ h ∷ []) 0 0 0 1
  walkE (open-as s) m δ h = one-asked (walkD (dead (facts with-store n key (store s) δ)) m δ s h)
  walkD true  m δ s h = made [] exhausted (skip m δ h ∷ []) 0 0 1 0
  walkD false m δ s h = walk m δ s h

  -- From some decisions
  start-from : Nat → Decisions → Hinted n A → Made n A
  start-from m δ h = walkE (check n k (nothing-known n) (bits-given key δ (vars n))) m δ h

-- The status. With fuel for all open keys of the list, asked once before the first decision, every
-- search of a tree with these keys ends. Else it's settled as in CA20F: for each skipped subtree the
-- same question, and where the answer is no, the ordinary search says how it ends.
finished : {n : Nat} {A : Set} → Bool → List ID → Made n A → Outcome A
finished true  js (made xs w us _ _ _ _) = outcome xs exhausted
finished false js (made xs w us _ _ _ _) = outcome xs (both w (settle (just js) us))
