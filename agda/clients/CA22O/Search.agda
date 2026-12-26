{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O, what runs: CA15E's search with CA19G's tools, so that the solver may have an
-- index, and with a report that keeps the skipped subtrees. CA19G's own search settles the
-- status on its way, and so can't say why a status isn't known.
--
-- The report is a data type with one constructor. Matching on it is one step in the
-- compiled program, where a record would be made again for each field that is used.
module CA22O.Search where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Status; cut; exhausted; both)
open import Meaning.Demand using (Ctx)
open import CA15E.Prune
open import CA18B.Hints using (size)
open import CA19G.Tools using (Tools; find-all)

data Made (n : Nat) (A : Set) : Set where
  made : List A → Status → List (Skip n A) → Made n A

-- What this keeps of CA15E's report
kept-of : {n : Nat} {A : Set} → Report n A → Made n A
kept-of R = made (found R) (walked R) (skipped R)

side-by-side : {n : Nat} {A : Set} → Made n A → Made n A → Made n A
side-by-side (made xs p us) (made ys q ws) = made (xs ++ ys) (both p q) (us ++ ws)

module Walk {Γ : Ctx} {ks : List ID} (T : Tools Γ ks) (k : Nat) {A : Set} where

  walk  : Nat → Decisions → Known (size ks) → Hinted (size ks) A → Made (size ks) A
  walkC : Maybe Bool → Nat → Decisions → Known (size ks) → ID → Hinted (size ks) A → Hinted (size ks) A → Made (size ks) A
  walkE : Checked (size ks) → Nat → Decisions → Hinted (size ks) A → Made (size ks) A
  walk m δ s (ret v)        = made (v ∷ []) exhausted []
  walk m δ s (choice i l r) = walkC (decided i δ) m δ s i l r
  walk m δ s fail           = made [] exhausted []
  walk m δ s (under cs h)   = walkE (check (size ks) k s cs) m δ h
  walkC (just false) m       δ s i l r = walk m δ s l
  walkC (just true)  m       δ s i l r = walk m δ s r
  walkC nothing      zero    δ s i l r = made [] cut []
  walkC nothing      (suc m) δ s i l r = side-by-side
    (walkE (check (size ks) k s (find-all T i false)) m ((i , false) ∷ δ) l)
    (walkE (check (size ks) k s (find-all T i true))  m ((i , true) ∷ δ) r)
  walkE refuted     m δ h = made [] exhausted (skip m δ h ∷ [])
  walkE (open-as s) m δ h = walk m δ s h
