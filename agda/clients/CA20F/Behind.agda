{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: what a skipped subtree owes. `h` and `g` are the same tree up to the end of
-- the guard. There `g` succeeds, and `h` goes on with anything. The search of `h` skips
-- only where `g` has no success. So the reference never gets behind the guard there, and
-- what it opens on the way are keys that `g` reads. Of keys behind the guard nothing is
-- asked, for the subtrees that are skipped. In the part that is walked they count.
module CA20F.Behind where

open import Kics.Base
open import Kics.Bag using (sym; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (start-all)
open import CA15E.Assignments
open import CA15E.Prune
open import CA15E.Sound
open import CA15E.Settled using (fewer)

module _ {n : Nat} {A : Set} where

  -- No hints
  Bare : Hinted n A → Set
  Bare (ret _)        = ⊤
  Bare (choice _ l r) = Bare l × Bare r
  Bare fail           = ⊤
  Bare (under _ _)    = ⊥

  Front : Hinted n A → Hinted n ⊤ → Set
  Front h              (ret _)           = Bare h
  Front (choice i l r) (choice j l′ r′)  = (i ≡ j) × (Front l l′ × Front r r′)
  Front fail           fail              = ⊤
  Front (under cs h)   (under ds g)      = (cs ≡ ds) × Front h g
  Front _              _                 = ⊥

module _ {A : Set} (n : Nat) (key : Var n → ID) (k : Nat) where

  -- A skipped subtree with its front, which has no success and reads only these keys
  record Lost (u : Skip n A) : Set where
    constructor lost
    field
      front  : Hinted n ⊤
      fits   : Front (subtree u) front
      barren : Barren (decisions u) (erase front)
      closed : Closed {A = ⊤} n key front

  private
    P  = prune n key k {A}
    PC = pruneC n key k {A}
    EC = enterC n key k {A}
    T  = told n key k {⊤}

    Imp : Decisions → Known n → Problem n → Hinted n ⊤ → Set
    Imp = Implied {⊤} n key

    -- What a decision adds
    branch : (δ : Decisions) (s : Known n) (i : ID) (b : Bool) (g c : Hinted n ⊤) → decided i δ ≡ nothing
           → ((e : Assignment) (v : ⊤) → e i ≡ b → Follows e (erase c) v → Follows e (erase g) v)
           → Imp δ s [] g → Imp ((i , b) ∷ δ) s (T i b) c
    branch δ s i b g c o into imp e v a f = let p = agrees-newest i b δ e a in
      fst (imp e v (agrees-less i b δ e o a) (into e v p f)) , bindings-hold {⊤} n key e i b p (vars n)

    checked : (δ : Decisions) (s t : Known n) (cs : Problem n) (g : Hinted n ⊤) → check n k s cs ≡ open-as t → Imp δ s cs g → Imp δ t [] g
    checked δ s t cs g r imp e v a f = let hs , c = imp e v a f in subst (Learnt {⊤} n key e) r (check-keeps {⊤} n key k s cs e hs c) , tt

    -- Behind the guard: some assignment is left, so nothing is refuted there.
    done : Hinted n ⊤
    done = ret tt

    not-refuted : (δ : Decisions) (s : Known n) (cs : Problem n) → Imp δ s cs done → check n k s cs ≡ refuted → ⊥
    not-refuted δ s cs imp r = refuted-barren {⊤} n key k δ s cs done imp r {tt} refl

    behind  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Bare h → Imp δ s [] done → Each Lost (skipped (P m δ s h))
    behindC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → decided i δ ≡ c → Bare l → Bare r → Imp δ s [] done
            → Each Lost (skipped (PC c m δ s i l r))
    behindE : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → check n k s cs ≡ c → Bare h → Imp δ s cs done
            → Each Lost (skipped (EC c m δ h))
    behind m δ s (ret _)        b         imp = tt
    behind m δ s (choice i l r) (bl , br) imp = behindC (decided i δ) m δ s i l r refl bl br imp
    behind m δ s fail           b         imp = tt
    behindC (just false) m       δ s i l r o bl br imp = behind m δ s l bl imp
    behindC (just true)  m       δ s i l r o bl br imp = behind m δ s r br imp
    behindC nothing      zero    δ s i l r o bl br imp = tt
    behindC nothing      (suc m) δ s i l r o bl br imp = each-++ (skipped (EC (check n k s (T i false)) m _ l))
      (behindE _ m _ s (T i false) l refl bl (branch δ s i false done done o (λ _ _ _ f → f) imp))
      (behindE _ m _ s (T i true)  r refl br (branch δ s i true  done done o (λ _ _ _ f → f) imp))
    behindE refuted     m δ s cs h r b imp = ⊥-elim (not-refuted δ s cs imp r)
    behindE (open-as t) m δ s cs h r b imp = behind m δ t h b (checked δ s t cs done r imp)

    before  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) (g : Hinted n ⊤) → Front h g → Justified n key g → Closed n key g → Imp δ s [] g
            → Each Lost (skipped (P m δ s h))
    beforeC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) (l′ r′ : Hinted n ⊤) → decided i δ ≡ c
            → Front l l′ × Front r r′ → Justified n key l′ × Justified n key r′ → Closed n key l′ × Closed n key r′ → Imp δ s [] (choice i l′ r′)
            → Each Lost (skipped (PC c m δ s i l r))
    beforeE : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) (g : Hinted n ⊤) → check n k s cs ≡ c
            → Front h g → Justified n key g → Closed n key g → Imp δ s cs g → Each Lost (skipped (EC c m δ h))
    before m δ s h              (ret _)          F j c imp = behind m δ s h F imp
    before m δ s (choice i l r) (choice .i l′ r′) (refl , F) j (_ , c) imp = beforeC (decided i δ) m δ s i l r l′ r′ refl F j c imp
    before m δ s fail           fail             F j c imp = tt
    before m δ s (under cs h)   (under .cs g)    (refl , F) (p , j) c imp = beforeE (check n k s cs) m δ s cs h g refl F j c λ e v a f → fst (imp e v a f) , p e v f
    beforeC (just false) m δ s i l r l′ r′ o (F , _) (j , _) (c , _) imp = before m δ s l l′ F j c λ e v a f →
      imp e v a (follow e false {i} {erase l′} {erase r′} (a i false o) f)
    beforeC (just true)  m δ s i l r l′ r′ o (_ , F) (_ , j) (_ , c) imp = before m δ s r r′ F j c λ e v a f →
      imp e v a (follow e true {i} {erase l′} {erase r′} (a i true o) f)
    beforeC nothing zero    δ s i l r l′ r′ o F j c imp = tt
    beforeC nothing (suc m) δ s i l r l′ r′ o (F , F′) (j , j′) (c , c′) imp = each-++ (skipped (EC (check n k s (T i false)) m _ l))
      (beforeE _ m _ s (T i false) l l′ refl F  j  c  (branch δ s i false (choice i l′ r′) l′ o (λ e v p → follow e false {i} {erase l′} {erase r′} p) imp))
      (beforeE _ m _ s (T i true)  r r′ refl F′ j′ c′ (branch δ s i true  (choice i l′ r′) r′ o (λ e v p → follow e true  {i} {erase l′} {erase r′} p) imp))
    beforeE refuted     m δ s cs h g r F j c imp = lost g F (refuted-barren n key k δ s cs g imp r) c , tt
    beforeE (open-as t) m δ s cs h g r F j c imp = before m δ t h g F j c (checked δ s t cs g r imp)

  all-lost : (m : Nat) (h : Hinted n A) (g : Hinted n ⊤) → Front h g → Justified n key g → Closed n key g → Each Lost (skipped (begin n key k m h))
  all-lost m h g F j c = before m [] (nothing-known n) h g F j c λ e _ _ _ → (start-all n (row {⊤} n key e) , tt) , tt

  ------------------------------------------------------------------------
  -- Fuel for the open keys of the front is enough for a lost subtree.

  private
    ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
    ≤-trans zero    b       c       p q = tt
    ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

    two : (p q : Status) → Exhausted p → Exhausted q → Exhausted (both p q)
    two exhausted exhausted _ _ = tt

    ends  : (m : Nat) (δ : Decisions) (h : Hinted n A) (g : Hinted n ⊤) → Front h g → Closed n key g → Barren δ (erase g) → opens n key δ ≤ m
          → Exhausted (status (search m δ (erase h)))
    endsC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Hinted n A) (l′ r′ : Hinted n ⊤) → decided i δ ≡ c → Front l l′ × Front r r′
          → Closed n key (choice i l′ r′) → ({v : ⊤} → DerivationC c δ i (erase l′) (erase r′) v → ⊥) → opens n key δ ≤ m
          → Exhausted (status (searchC c m δ i (erase l) (erase r)))
    ends m δ h              (ret _)           F c b p = ⊥-elim (b {tt} refl)
    ends m δ (choice i l r) (choice .i l′ r′) (refl , F) c b p = endsC (decided i δ) m δ i l r l′ r′ refl F c b p
    ends m δ fail           fail              F c b p = tt
    ends m δ (under _ h)    (under _ g)       (_ , F) c b p = ends m δ h g F c b p
    endsC (just false) m δ i l r l′ r′ o (F , _) (_ , c , _) b p = ends m δ l l′ F c b p
    endsC (just true)  m δ i l r l′ r′ o (_ , F) (_ , _ , c) b p = ends m δ r r′ F c b p
    endsC nothing m δ i l r l′ r′ o (F , F′) ((x , refl) , c , c′) b p = opened m λ d → ≤-trans (suc (opens n key ((i , d) ∷ δ))) (opens n key δ) m (fewer n key x d δ o) p
      where
      opened : (m : Nat) → ((d : Bool) → suc (opens n key ((i , d) ∷ δ)) ≤ m) → Exhausted (status (searchC nothing m δ i (erase l) (erase r)))
      opened zero    q = ⊥-elim (q false)
      opened (suc m) q = two _ _ (ends m _ l l′ F c (λ d → b (inl d)) (q false)) (ends m _ r r′ F′ c′ (λ d → b (inr d)) (q true))

  lost-ends : (u : Skip n A) → Lost u → opens n key (decisions u) ≤ fuel u → Exhausted (status (search (fuel u) (decisions u) (erase (subtree u))))
  lost-ends u (lost g F b c) p = ends (fuel u) (decisions u) (subtree u) g F c b p
