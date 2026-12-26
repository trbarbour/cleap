{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L: the test of a skipped subtree never changes on the way to it. CA15E's search
-- skips only before the end of the guard (CA20F.Behind). Up to there every open choice is
-- a key of the list, so it takes one from the price and one from the fuel. Whether the
-- price is covered was settled before the first choice.
--
-- `js` is the list that is counted. It may be another one than the solver's.
module CA22L.Level where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language renaming (Var to Unknown)
open import CA13H.Store using (start-all)
open import CA15E.Assignments
open import CA15E.Prune
open import CA15E.Sound
open import CA18B.Hints using (size; key)
open import CA18B.Justified using (Known-key)
open import CA20F.Behind using (Bare; Front)
open import CA22L.Cost

-- Every choice in a tree is in the list.
Drawn : (js : List ID) {n : Nat} {A : Set} → Hinted n A → Set
Drawn js (ret _)        = ⊤
Drawn js (choice i l r) = Known-key js i × (Drawn js l × Drawn js r)
Drawn js fail           = ⊤
Drawn js (under _ h)    = Drawn js h

module _ {A : Set} (n : Nat) (at : Unknown n → ID) (k : Nat) (js : List ID) (once : Once js) (b : Bool) where

  covers : Nat → Decisions → Bool
  covers m δ = at-most (price js δ) m

  -- What is said of a skipped subtree is `b`.
  Says-b : Skip n A → Set
  Says-b u = covers (fuel u) (decisions u) ≡ b

  private
    P  = prune n at k {A}
    PC = pruneC n at k {A}
    EC = enterC n at k {A}
    T  = told n at k {⊤}

    Imp : Decisions → Known n → Problem n → Hinted n ⊤ → Set
    Imp = Implied {⊤} n at

    spent : (i : ID) (d : Bool) (δ : Decisions) (m : Nat) → decided i δ ≡ nothing → Known-key js i → covers (suc m) δ ≡ b → covers m ((i , d) ∷ δ) ≡ b
    spent i d δ m o x e = trans (sym (cong (λ c → at-most c (suc m)) (price-listed i d δ js once o x))) e

    branch : (δ : Decisions) (s : Known n) (i : ID) (d : Bool) (g c : Hinted n ⊤) → decided i δ ≡ nothing
           → ((e : Assignment) (v : ⊤) → e i ≡ d → Follows e (erase c) v → Follows e (erase g) v)
           → Imp δ s [] g → Imp ((i , d) ∷ δ) s (T i d) c
    branch δ s i d g c o into imp e v a f = let p = agrees-newest i d δ e a in
      fst (imp e v (agrees-less i d δ e o a) (into e v p f)) , bindings-hold {⊤} n at e i d p (vars n)

    checked : (δ : Decisions) (s t : Known n) (cs : Problem n) (g : Hinted n ⊤) → check n k s cs ≡ open-as t → Imp δ s cs g → Imp δ t [] g
    checked δ s t cs g r imp e v a f = let hs , c = imp e v a f in subst (Learnt {⊤} n at e) r (check-keeps {⊤} n at k s cs e hs c) , tt

    done : Hinted n ⊤
    done = ret tt

    -- Behind the guard nothing is skipped, whatever is asked of a skipped subtree.
    behind  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Bare h → Imp δ s [] done → Each Says-b (skipped (P m δ s h))
    behindC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → decided i δ ≡ c → Bare l → Bare r → Imp δ s [] done
            → Each Says-b (skipped (PC c m δ s i l r))
    behindE : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → check n k s cs ≡ c → Bare h → Imp δ s cs done
            → Each Says-b (skipped (EC c m δ h))
    behind m δ s (ret _)        _         imp = tt
    behind m δ s (choice i l r) (bl , br) imp = behindC (decided i δ) m δ s i l r refl bl br imp
    behind m δ s fail           _         imp = tt
    behindC (just false) m       δ s i l r o bl br imp = behind m δ s l bl imp
    behindC (just true)  m       δ s i l r o bl br imp = behind m δ s r br imp
    behindC nothing      zero    δ s i l r o bl br imp = tt
    behindC nothing      (suc m) δ s i l r o bl br imp = each-++ (skipped (EC (check n k s (T i false)) m _ l))
      (behindE _ m _ s (T i false) l refl bl (branch δ s i false done done o (λ _ _ _ f → f) imp))
      (behindE _ m _ s (T i true)  r refl br (branch δ s i true  done done o (λ _ _ _ f → f) imp))
    behindE refuted     m δ s cs h r _  imp = ⊥-elim (refuted-barren {⊤} n at k δ s cs done imp r {tt} refl)
    behindE (open-as t) m δ s cs h r bh imp = behind m δ t h bh (checked δ s t cs done r imp)

    before  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) (g : Hinted n ⊤) → Front h g → Justified n at g → Drawn js g → Imp δ s [] g
            → covers m δ ≡ b → Each Says-b (skipped (P m δ s h))
    beforeC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) (l′ r′ : Hinted n ⊤) → decided i δ ≡ c
            → Front l l′ × Front r r′ → Justified n at l′ × Justified n at r′ → Drawn js (choice {n} i l′ r′) → Imp δ s [] (choice i l′ r′)
            → covers m δ ≡ b → Each Says-b (skipped (PC c m δ s i l r))
    beforeE : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) (g : Hinted n ⊤) → check n k s cs ≡ c
            → Front h g → Justified n at g → Drawn js g → Imp δ s cs g → covers m δ ≡ b → Each Says-b (skipped (EC c m δ h))
    before m δ s h              (ret _)           F j c imp q = behind m δ s h F imp
    before m δ s (choice i l r) (choice .i l′ r′) (refl , F) j c imp q = beforeC (decided i δ) m δ s i l r l′ r′ refl F j c imp q
    before m δ s fail           fail              F j c imp q = tt
    before m δ s (under cs h)   (under .cs g)     (refl , F) (p , j) c imp q =
      beforeE (check n k s cs) m δ s cs h g refl F j c (λ e v a f → fst (imp e v a f) , p e v f) q
    beforeC (just false) m δ s i l r l′ r′ o (F , _) (j , _) (_ , c , _) imp q = before m δ s l l′ F j c (λ e v a f →
      imp e v a (follow e false {i} {erase l′} {erase r′} (a i false o) f)) q
    beforeC (just true)  m δ s i l r l′ r′ o (_ , F) (_ , j) (_ , _ , c) imp q = before m δ s r r′ F j c (λ e v a f →
      imp e v a (follow e true {i} {erase l′} {erase r′} (a i true o) f)) q
    beforeC nothing zero    δ s i l r l′ r′ o F j c imp q = tt
    beforeC nothing (suc m) δ s i l r l′ r′ o (F , F′) (j , j′) (x , c , c′) imp q = each-++ (skipped (EC (check n k s (T i false)) m _ l))
      (beforeE _ m _ s (T i false) l l′ refl F  j  c  (branch δ s i false (choice i l′ r′) l′ o (λ e v p → follow e false {i} {erase l′} {erase r′} p) imp) (spent i false δ m o x q))
      (beforeE _ m _ s (T i true)  r r′ refl F′ j′ c′ (branch δ s i true  (choice i l′ r′) r′ o (λ e v p → follow e true  {i} {erase l′} {erase r′} p) imp) (spent i true δ m o x q))
    beforeE refuted     m δ s cs h g r F j c imp q = q , tt
    beforeE (open-as t) m δ s cs h g r F j c imp q = before m δ t h g F j c (checked δ s t cs g r imp) q

  all-say : (m : Nat) (h : Hinted n A) (g : Hinted n ⊤) → Front h g → Justified n at g → Drawn js g → at-most (size js) m ≡ b
          → Each Says-b (skipped (begin n at k m h))
  all-say m h g F j c q = before m [] (nothing-known n) h g F j c (λ e _ _ _ → (start-all n (row {⊤} n at e) , tt) , tt)
    (trans (cong (λ c → at-most c m) (price-at-first js)) q)
