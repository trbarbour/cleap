{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22K, when CA20L's product is right although the two trees have a key in common. It is
-- enough that each SUCCESS of the first tree leaves the keys of the second one as it found them.
-- A key that the caller has decided before is no obstacle, and neither is one that is decided
-- only on ways that fail.
module CA22K.Condition where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.States using (sameID-true)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; agree-left ; agree-right ; agree-++ ; both-extended)
open import CA13I.Replay using (Trace ; trace ; made ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair ; product ; Separate)

private variable
  A B C X : Set

Each : (A → Set) → List A → Set
Each P []       = ⊤
Each P (x ∷ xs) = P x × Each P xs

-- For every left success: what it decided, put before the caller's decisions, changes nothing
-- that the second tree asks for.
Harmless : Nat → Decisions → Tree A → Tree B → Set
Harmless n δ t u = Each (λ x → Agree (keys u) δ (made x ++ δ)) (answers (traced n δ t))

private
  each-left : (P : A → Set) (xs ys : List A) → Each P (xs ++ ys) → Each P xs
  each-left P []       ys e       = tt
  each-left P (x ∷ xs) ys (p , e) = p , each-left P xs ys e

  each-right : (P : A → Set) (xs ys : List A) → Each P (xs ++ ys) → Each P ys
  each-right P []       ys e       = e
  each-right P (x ∷ xs) ys (p , e) = each-right P xs ys e

  each-both : (P : A → Set) (xs ys : List A) → Each P xs → Each P ys → Each P (xs ++ ys)
  each-both P []       ys e       g = g
  each-both P (x ∷ xs) ys (p , e) g = p , each-both P xs ys e g

  lower : (n m : Nat) → suc n ≤ m → n ≤ m
  lower zero    m       p = tt
  lower (suc n) (suc m) p = lower n m p

-- An answer that is put into a pair at the end, or by the worker
walk-ret  : (g : A → B) (h : Worker B C) (n : Nat) (own δ : Decisions) (t : Tree A) → walk (λ m o a → h m o (g a)) n own δ t ≡ walk h n own δ (t >>=ᵀ λ a → ret (g a))
walk-retC : (d : Maybe Bool) (g : A → B) (h : Worker B C) (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A)
          → walkC (λ m o a → h m o (g a)) d n own δ i l r ≡ walkC h d n own δ i (l >>=ᵀ λ a → ret (g a)) (r >>=ᵀ λ a → ret (g a))
walk-ret g h n own δ (ret a)        = refl
walk-ret g h n own δ (choice i l r) = walk-retC (decided i δ) g h n own δ i l r
walk-ret g h n own δ fail           = refl
walk-retC (just false) g h n       own δ i l r = walk-ret g h n own δ l
walk-retC (just true)  g h n       own δ i l r = walk-ret g h n own δ r
walk-retC nothing      g h zero    own δ i l r = refl
walk-retC nothing      g h (suc n) own δ i l r = joined (walk-ret g h n _ _ l) (walk-ret g h n _ _ r)

------------------------------------------------------------------------
-- The part of a tree that a search with these decisions and this fuel can reach. What lies
-- beyond is replaced by a failure. The split that can't be paid for stays, and so does its key.

trimmed  : Nat → Decisions → Tree B → Tree B
trimmedC : Maybe Bool → Nat → Decisions → ID → Tree B → Tree B → Tree B
trimmed n δ (ret b)        = ret b
trimmed n δ (choice i l r) = trimmedC (decided i δ) n δ i l r
trimmed n δ fail           = fail
trimmedC (just false) n       δ i l r = choice i (trimmed n δ l) fail
trimmedC (just true)  n       δ i l r = choice i fail (trimmed n δ r)
trimmedC nothing      zero    δ i l r = choice i fail fail
trimmedC nothing      (suc n) δ i l r = choice i (trimmed n ((i , false) ∷ δ) l) (trimmed n ((i , true) ∷ δ) r)

-- Nothing is lost for a caller with no more fuel, who has decided the keys that are left alike.
trimmed-walk : (h : Worker B C) (u : Tree B) (n m : Nat) (own δ ε : Decisions) → m ≤ n → Agree (keys (trimmed n δ u)) δ ε
             → walk h m own ε (trimmed n δ u) ≡ walk h m own ε u
trimmed-walk h (ret b)        n m own δ ε p a = refl
trimmed-walk {B = B} h (choice i l r) n m own δ ε p a = go (decided i δ) n m refl p a
  where
  go : (d : Maybe Bool) (n m : Nat) → decided i δ ≡ d → m ≤ n → Agree (keys (trimmedC d n δ i l r)) δ ε
     → walk h m own ε (trimmedC d n δ i l r) ≡ walkC h (decided i ε) m own ε i l r
  go (just false) n m q p (e , a) = trans (at (trimmed n δ l) fail) (trans (trimmed-walk h l n m own δ ε p (agree-left (keys (trimmed n δ l)) [] a)) (sym (at l r)))
    where
    at : (x y : Tree B) → walkC h (decided i ε) m own ε i x y ≡ walk h m own ε x
    at x y = cong (λ d → walkC h d m own ε i x y) (trans (sym e) q)
  go (just true)  n m q p (e , a) = trans (at fail (trimmed n δ r)) (trans (trimmed-walk h r n m own δ ε p a) (sym (at l r)))
    where
    at : (x y : Tree B) → walkC h (decided i ε) m own ε i x y ≡ walk h m own ε y
    at x y = cong (λ d → walkC h d m own ε i x y) (trans (sym e) q)
  go nothing zero    zero    q p (e , a) = trans (at fail fail) (sym (at l r))
    where
    at : (x y : Tree B) → walkC h (decided i ε) zero own ε i x y ≡ outcome [] cut
    at x y = cong (λ d → walkC h d zero own ε i x y) (trans (sym e) q)
  go nothing zero    (suc m) q () a
  go nothing (suc n) zero    q p (e , a) = trans (at _ _) (sym (at l r))
    where
    at : (x y : Tree B) → walkC h (decided i ε) zero own ε i x y ≡ outcome [] cut
    at x y = cong (λ d → walkC h d zero own ε i x y) (trans (sym e) q)
  go nothing (suc n) (suc m) q p (e , a) = trans (at L R) (trans (joined
      (trimmed-walk h l n m _ ((i , false) ∷ δ) ((i , false) ∷ ε) p (both-extended (keys L) i false (agree-left (keys L) (keys R) a)))
      (trimmed-walk h r n m _ ((i , true) ∷ δ) ((i , true) ∷ ε) p (both-extended (keys R) i true (agree-right (keys L) (keys R) a)))) (sym (at l r)))
    where
    L = trimmed n ((i , false) ∷ δ) l
    R = trimmed n ((i , true) ∷ δ) r
    at : (x y : Tree B) → walkC h (decided i ε) (suc m) own ε i x y ≡ join (walk h m ((i , false) ∷ own) ((i , false) ∷ ε) x) (walk h m ((i , true) ∷ own) ((i , true) ∷ ε) y)
    at x y = cong (λ d → walkC h d (suc m) own ε i x y) (trans (sym e) q)
trimmed-walk h fail           n m own δ ε p a = refl

------------------------------------------------------------------------
-- The theorem. The record is made from `v`, which may be the second tree or its reachable part.

module _ {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C)
  (fits : (m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b))) where

  private
    module Along (u v : Tree B) (n₀ : Nat) (δ₀ : Decisions)
      (same : (g : Worker B C) (m : Nat) (own ε : Decisions) → m ≤ n₀ → Agree (keys v) δ₀ ε → walk g m own ε v ≡ walk g m own ε u) where

      Kept : Trace A → Set
      Kept x = Agree (keys v) δ₀ (made x ++ δ₀)

      r : Worker A C
      r m own a = select (use own a) m (gather f n₀ 0 [] δ₀ v)

      along  : (n : Nat) (own : Decisions) (t : Tree A) → n ≤ n₀ → Each Kept (answers (walk traces n own (own ++ δ₀) t)) → walk r n own (own ++ δ₀) t ≡ walk h n own (own ++ δ₀) (pair t u)
      alongC : (d : Maybe Bool) (n : Nat) (own : Decisions) (i : ID) (t t′ : Tree A) → n ≤ n₀ → Each Kept (answers (walkC traces d n own (own ++ δ₀) i t t′))
             → walkC r d n own (own ++ δ₀) i t t′ ≡ walkC h d n own (own ++ δ₀) i (pair t u) (pair t′ u)
      along n own (ret a)         p (e , _) = trans (select-right f (use own a) (λ k o b → h k o (a , b)) own (λ k o b → fits k own o a b) v n n₀ δ₀ (own ++ δ₀) p e)
        (trans (same (λ k o b → h k o (a , b)) n own (own ++ δ₀) p e) (walk-ret (a ,_) h n own (own ++ δ₀) u))
      along n own (choice i t t′) p e       = alongC (decided i (own ++ δ₀)) n own i t t′ p e
      along n own fail            p e       = refl
      alongC (just false) n       own i t t′ p e = along n own t p e
      alongC (just true)  n       own i t t′ p e = along n own t′ p e
      alongC nothing      zero    own i t t′ p e = refl
      alongC nothing      (suc n) own i t t′ p e = joined
        (along n ((i , false) ∷ own) t (lower n n₀ p) (each-left Kept xs ys e)) (along n ((i , true) ∷ own) t′ (lower n n₀ p) (each-right Kept xs ys e))
        where
        xs = answers (walk traces n ((i , false) ∷ own) ((i , false) ∷ (own ++ δ₀)) t)
        ys = answers (walk traces n ((i , true) ∷ own) ((i , true) ∷ (own ++ δ₀)) t′)

      whole : (t : Tree A) → Harmless n₀ δ₀ t v → product f use n₀ δ₀ t v ≡ walk h n₀ [] δ₀ (pair t u)
      whole t e = along n₀ [] t (≤-refl n₀) (subst (λ o → Each Kept (answers o)) (sym (walk-traced n₀ δ₀ t)) e)

  -- CA20L's `product` as it stands
  harmless-right : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → Harmless n δ t u → product f use n δ t u ≡ walk h n [] δ (pair t u)
  harmless-right t u n δ = Along.whole u u n δ (λ _ _ _ _ _ _ → refl) t

  -- Only what the limit lets the record reach has to be left alone.
  reachable-right : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → Harmless n δ t (trimmed n δ u) → product f use n δ t (trimmed n δ u) ≡ walk h n [] δ (pair t u)
  reachable-right t u n δ = Along.whole u (trimmed n δ u) n δ (λ g m own ε → trimmed-walk g u n m own δ ε) t

------------------------------------------------------------------------
-- Two conditions on the keys alone that are enough

-- Every common key was decided by the caller.
Settled : Decisions → Tree A → Tree B → Set
Settled δ t u = (i : ID) → i occurs-in t → i occurs-in u → decided i δ ≡ nothing → ⊥

separate-settled : (δ : Decisions) (t : Tree A) (u : Tree B) → Separate t u → Settled δ t u
separate-settled δ t u s i o o′ _ = s i o o′

-- What was decided stays so.
Keeps : Decisions → Decisions → Set
Keeps δ ε = (i : ID) → decided i ε ≡ nothing → decided i δ ≡ nothing

keeps-more : (δ ε : Decisions) (i : ID) (b : Bool) → Keeps δ ε → Keeps δ ((i , b) ∷ ε)
keeps-more δ ε i b k j e with sameID j i
... | false = k j e
keeps-more δ ε i b k j () | true

decided-past : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i ((j , b) ∷ δ) ≡ decided i δ
decided-past i j b δ no with sameID i j in e
... | true  = ⊥-elim (no (sameID-true i j e))
... | false = refl

module _ {B : Set} (δ₀ : Decisions) where

  -- A new decision on a key that the tree doesn't have changes nothing there.
  unseen : (u : Tree B) (j : ID) (b : Bool) {ε : Decisions} → (j occurs-in u → ⊥) → Agree (keys u) δ₀ ε → Agree (keys u) δ₀ ((j , b) ∷ ε)
  unseen (ret _)        j b no a       = tt
  unseen (choice i l r) j b {ε} no (e , a) = trans e (sym (decided-past i j b ε (λ q → no (inl (sym q))))) ,
    agree-++ (keys l) (keys r) (unseen l j b (λ o → no (inr (inl o))) (agree-left (keys l) (keys r) a)) (unseen r j b (λ o → no (inr (inr o))) (agree-right (keys l) (keys r) a))
  unseen fail           j b no a       = tt

  private
    settled-on  : (u : Tree B) (n : Nat) (own : Decisions) (t : Tree A) → Settled δ₀ t u → Keeps δ₀ (own ++ δ₀) → Agree (keys u) δ₀ (own ++ δ₀)
                → Each (λ x → Agree (keys u) δ₀ (made x ++ δ₀)) (answers (walk traces n own (own ++ δ₀) t))
    settled-onC : (d : Maybe Bool) (u : Tree B) (n : Nat) (own : Decisions) (i : ID) (t t′ : Tree A) → decided i (own ++ δ₀) ≡ d → Settled δ₀ (choice i t t′) u → Keeps δ₀ (own ++ δ₀) → Agree (keys u) δ₀ (own ++ δ₀)
                → Each (λ x → Agree (keys u) δ₀ (made x ++ δ₀)) (answers (walkC traces d n own (own ++ δ₀) i t t′))
    settled-on u n own (ret a)         s k e = e , tt
    settled-on u n own (choice i t t′) s k e = settled-onC (decided i (own ++ δ₀)) u n own i t t′ refl s k e
    settled-on u n own fail            s k e = tt
    settled-onC (just false) u n       own i t t′ q s k e = settled-on u n own t (λ j o → s j (inr (inl o))) k e
    settled-onC (just true)  u n       own i t t′ q s k e = settled-on u n own t′ (λ j o → s j (inr (inr o))) k e
    settled-onC nothing      u zero    own i t t′ q s k e = tt
    settled-onC nothing      u (suc n) own i t t′ q s k e = each-both _ (answers (walk traces n _ ((i , false) ∷ (own ++ δ₀)) t)) _
      (settled-on u n ((i , false) ∷ own) t (λ j o → s j (inr (inl o))) (keeps-more δ₀ (own ++ δ₀) i false k) (unseen u i false no e))
      (settled-on u n ((i , true) ∷ own) t′ (λ j o → s j (inr (inr o))) (keeps-more δ₀ (own ++ δ₀) i true k) (unseen u i true no e))
      where
      no : i occurs-in u → ⊥
      no o = s i (inl refl) o (k i q)

  settled-harmless : (n : Nat) (t : Tree A) (u : Tree B) → Settled δ₀ t u → Harmless n δ₀ t u
  settled-harmless n t u s = subst (λ o → Each _ (answers o)) (walk-traced n δ₀ t) (settled-on u n [] t s (λ i e → e) (agree-refl (keys u) δ₀))

-- And of the first tree only what the search reaches
trimmed-harmless : (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Harmless n δ (trimmed n δ t) u → Harmless n δ t u
trimmed-harmless n δ t u = subst (λ o → Each (λ x → Agree (keys u) δ (made x ++ δ)) (answers o))
  (trans (sym (walk-traced n δ (trimmed n δ t))) (trans (trimmed-walk traces t n n [] δ δ (≤-refl n) (agree-refl _ δ)) (walk-traced n δ t)))
