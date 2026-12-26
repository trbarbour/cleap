{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20H, the control: CA15E's pruned search as it was written before the repair.
-- `visit` takes the rest of the search directly, so a compiled program searches again for
-- each field that is used. Only the counts in ca20h/run.py tell it from
-- the repaired search. Nothing else should import it.
module CA20H.Unfolded where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Status; cut; exhausted; both; Outcome; outcome)
open import CA13H.Language
open import CA15E.Prune

module _ (n : Nat) (key : Var n → ID) (k : Nat) {A : Set} where

  pruneᵁ  : Nat → Decisions → Known n → Hinted n A → Report n A
  pruneCᵁ : Maybe Bool → Nat → Decisions → Known n → ID → Hinted n A → Hinted n A → Report n A
  enterᵁ  : Nat → Decisions → Known n → Problem n → Hinted n A → Report n A
  enterCᵁ : Checked n → Nat → Decisions → Hinted n A → Report n A
  pruneᵁ m δ s (ret v)        = report (v ∷ []) exhausted [] 1 0
  pruneᵁ m δ s (choice i l r) = visit (pruneCᵁ (decided i δ) m δ s i l r)
  pruneᵁ m δ s fail           = report [] exhausted [] 1 0
  pruneᵁ m δ s (under cs h)   = enterᵁ m δ s cs h
  pruneCᵁ (just false) m       δ s i l r = pruneᵁ m δ s l
  pruneCᵁ (just true)  m       δ s i l r = pruneᵁ m δ s r
  pruneCᵁ nothing      zero    δ s i l r = report [] cut [] 0 0
  pruneCᵁ nothing      (suc m) δ s i l r =
    beside (enterᵁ m ((i , false) ∷ δ) s (told n key k {A} i false) l) (enterᵁ m ((i , true) ∷ δ) s (told n key k {A} i true) r)
  enterᵁ m δ s cs h = look-at (looks n k (store s) (owed s ++ cs)) (enterCᵁ (check n k s cs) m δ h)
  enterCᵁ refuted     m δ h = report [] exhausted (skip m δ h ∷ []) 0 0
  enterCᵁ (open-as s) m δ h = pruneᵁ m δ s h

  beginᵁ : Nat → Hinted n A → Report n A
  beginᵁ m h = pruneᵁ m [] (nothing-known n) h

  finishᵁ : Report n A → Outcome A
  finishᵁ R = outcome (found R) (both (walked R) (settle n key k (skipped R)))
