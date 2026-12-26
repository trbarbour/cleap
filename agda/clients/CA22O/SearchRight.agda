{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O: the search with any tools that agree gives CA15E's report, in what is kept.
module CA22O.SearchRight where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime using (ID; Decisions; decided)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx)
open import CA15E.Prune
open import CA18B.Hints using (size; key)
open import CA19G.Tools using (Tools; find-all)
open import CA19G.Right using (Agrees)
open import CA22O.Search

module _ {Γ : Ctx} {γ : Envᴸ Γ} {ks : List ID} {T : Tools Γ ks} (a : Agrees γ ks T) (k : Nat) {A : Set} where

  open Walk T k {A}

  private
    n = size ks

    two : {f : Made n A → Made n A → Made n A} {x x′ y y′ : Made n A} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
    two refl refl = refl

  walk-kept  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → walk m δ s h ≡ kept-of (prune n (key ks) k m δ s h)
  walkC-kept : (d : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → walkC d m δ s i l r ≡ kept-of (pruneC n (key ks) k d m δ s i l r)
  walkE-kept : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → walkE c m δ h ≡ kept-of (enterC n (key ks) k c m δ h)
  walk-kept m δ s (ret v)        = refl
  walk-kept m δ s (choice i l r) = walkC-kept (decided i δ) m δ s i l r
  walk-kept m δ s fail           = refl
  walk-kept m δ s (under cs h)   = walkE-kept (check n k s cs) m δ h
  walkC-kept (just false) m       δ s i l r = walk-kept m δ s l
  walkC-kept (just true)  m       δ s i l r = walk-kept m δ s r
  walkC-kept nothing      zero    δ s i l r = refl
  walkC-kept nothing      (suc m) δ s i l r = two {side-by-side} (branch false l) (branch true r)
    where
    branch : (b : Bool) (h : Hinted n A) → walkE (check n k s (find-all T i b)) m ((i , b) ∷ δ) h ≡ kept-of (enter n (key ks) k m ((i , b) ∷ δ) s (told n (key ks) k {A} i b) h)
    branch b h = trans (cong (λ cs → walkE (check n k s cs) m ((i , b) ∷ δ) h) (Agrees.all-same a i b)) (walkE-kept (check n k s (bindings (key ks) i b (vars n))) m ((i , b) ∷ δ) h)
  walkE-kept refuted     m δ h = refl
  walkE-kept (open-as s) m δ h = walk-kept m δ s h
