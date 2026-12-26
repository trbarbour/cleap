{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20H: the repair changes no result. For every tree, fuel, budget and store the
-- repaired search gives the report that the unrepaired one gave: answers, status of the
-- walk, skipped subtrees in their order, and both counts. A settled report is the same by
-- computation, which is why no proof that uses `finish` had to change.
module CA20H.Same where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (ID; Decisions; decided)
open import CA13H.Language
open import CA15E.Prune
open import CA15E.Sound using (begin)
open import CA20H.Unfolded

module _ (n : Nat) (key : Var n → ID) (k : Nat) {A : Set} where

  private
    two : {R R′ S S′ : Report n A} → R ≡ R′ → S ≡ S′ → beside R S ≡ beside R′ S′
    two refl refl = refl

  prune-same  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → prune n key k m δ s h ≡ pruneᵁ n key k m δ s h
  pruneC-same : (d : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → pruneC n key k d m δ s i l r ≡ pruneCᵁ n key k d m δ s i l r
  enter-same  : (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → enter n key k m δ s cs h ≡ enterᵁ n key k m δ s cs h
  enterC-same : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → enterC n key k c m δ h ≡ enterCᵁ n key k c m δ h
  prune-same m δ s (ret v)        = refl
  prune-same m δ s (choice i l r) = cong visit (pruneC-same (decided i δ) m δ s i l r)
  prune-same m δ s fail           = refl
  prune-same m δ s (under cs h)   = enter-same m δ s cs h
  pruneC-same (just false) m       δ s i l r = prune-same m δ s l
  pruneC-same (just true)  m       δ s i l r = prune-same m δ s r
  pruneC-same nothing      zero    δ s i l r = refl
  pruneC-same nothing      (suc m) δ s i l r = two (enter-same m _ s _ l) (enter-same m _ s _ r)
  enter-same m δ s cs h = cong (look-at (looks n k (store s) (owed s ++ cs))) (enterC-same (check n k s cs) m δ h)
  enterC-same refuted     m δ h = refl
  enterC-same (open-as s) m δ h = prune-same m δ s h

  report-same : (m : Nat) (h : Hinted n A) → begin n key k m h ≡ beginᵁ n key k m h
  report-same m h = prune-same m [] (nothing-known n) h

  finish-same : (R : Report n A) → finish n key k R ≡ finishᵁ n key k R
  finish-same R = refl

  outcome-same : (m : Nat) (h : Hinted n A) → finish n key k (begin n key k m h) ≡ finishᵁ n key k (beginᵁ n key k m h)
  outcome-same m h = cong (finishᵁ n key k) (report-same m h)
