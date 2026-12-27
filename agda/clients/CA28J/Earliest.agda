{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28J, how early two searches with first limit 0 can differ for one budget only.
--
--   `not-before-3`   such a difference is at 3 or later, for all trees and both stores;
--   `leaf-apart`     a leaf and a choice differ at 1 and at 2, so for more than one budget;
--   `same-within-2`  no caller with a budget of 2 tells two choices apart, however it asks;
--   `at-three`       the pages for 3 differ just if one left side is an answer that the other
--                    isn't. No search is over then;
--   `cost-apart`     a reply with its cost tells a leaf from a choice for all larger quotas.
module CA28J.Earliest where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in)
open import CA23C.Trace using (Trace; ended; going; silent; yields; Read; reading; read; made; Shown; Reply; reply; Charge; Fair; Plan)
open import CA24C.Exact using (no-difference)
open import CA24C.Observed using (notes; watched-in)
open import CA25K.Probing using (look; look-counted)
open import CA25K.Reading using (shown-of; reply-of; look-is; look-counted-is)
open import CA28J.Roots

private variable
  A : Set

-- Pages for as many answers as transitions that differ for this budget, and for no other.
Alone : {h h′ : Keeping} → SessionIn h A → SessionIn h′ A → Nat → Set
Alone {h = h} {h′} x y b = (look h (b answers-within b) x ≡ look h′ (b answers-within b) y → ⊥)
                         × ((w : Nat) → (w ≡ b → ⊥) → look h (w answers-within w) x ≡ look h′ (w answers-within w) y)

private
  found-in : Maybe A → List A
  found-in nothing  = []
  found-in (just v) = v ∷ []

  exhausted≢cut : exhausted ≡ cut → ⊥
  exhausted≢cut ()

module _ (h : Keeping) where

  -- The pages of a leaf: all the same after the first.
  leaf-page : (l : Maybe A) (w : Nat) → look h (suc w answers-within suc w) (start h (tree (leaf l))) ≡ (found-in l , exhausted)
  leaf-page l w = trans (look-is h (suc w) (suc w) (suc w) _ (≤-refl w)) (trans (cong (λ t → shown-of (read (suc w) (suc w) t)) (leaf-notes h l w)) (by l w))
    where
    by : (l : Maybe _) (w : Nat) → shown-of (read (suc w) (suc w) (note l ended)) ≡ (found-in l , exhausted)
    by nothing  zero    = refl
    by nothing  (suc w) = refl
    by (just v) zero    = refl
    by (just v) (suc w) = refl

  page-0 : (t : Tree A) → look h (0 answers-within 0) (start h t) ≡ ([] , cut)
  page-0 t = trans (look-is h 0 0 0 (start h t) tt) (cong (λ t → shown-of (read 0 0 t)) (notes-0 h t))

  module _ (i : ID) (l r : Tree A) where

    page-1 : look h (1 answers-within 1) (start h (choice i l r)) ≡ ([] , cut)
    page-1 = trans (look-is h 1 1 1 _ tt) (cong (λ t → shown-of (read 1 1 t)) (notes-1 h i l r))

    page-2 : look h (2 answers-within 2) (start h (choice i l r)) ≡ ([] , cut)
    page-2 = trans (look-is h 2 2 2 _ tt) (cong (λ t → shown-of (read 2 2 t)) (notes-2 h i l r))

    page-3 : look h (3 answers-within 3) (start h (choice i l r)) ≡ (found-in (answer-of l) , cut)
    page-3 = trans (look-is h 3 3 3 _ tt) (trans (cong (λ t → shown-of (read 3 3 t)) (notes-3 h i l r)) (by (answer-of l)))
      where
      by : (l : Maybe A) → shown-of (read 3 3 (silent (silent (note l going)))) ≡ (found-in l , cut)
      by nothing  = refl
      by (just v) = refl

module _ (h h′ : Keeping) where

  -- A leaf against a choice that waits. Its page is over, and the choice's isn't.
  leaf-apart : (l : Maybe A) (i : ID) (t u : Tree A)
             → (look h (1 answers-within 1) (start h (tree (leaf l))) ≡ look h′ (1 answers-within 1) (start h′ (choice i t u)) → ⊥)
             × (look h (2 answers-within 2) (start h (tree (leaf l))) ≡ look h′ (2 answers-within 2) (start h′ (choice i t u)) → ⊥)
  leaf-apart l i t u = (λ e → exhausted≢cut (cong snd (trans (sym (leaf-page h l 0)) (trans e (page-1 h′ i t u)))))
                     , (λ e → exhausted≢cut (cong snd (trans (sym (leaf-page h l 1)) (trans e (page-2 h′ i t u)))))

  -- Two choices: the notes for 2 transitions are the same, so no caller sees more.
  same-within-2 : (i j : ID) (l r t u : Tree A) (c : Charge) → Fair c → (P : Plan A)
                → watched-in h c 2 P (start h (choice i l r)) ≡ watched-in h′ c 2 P (start h′ (choice j t u))
  same-within-2 i j l r t u = no-difference h h′ _ _ 2 (trans (notes-2 h i l r) (sym (notes-2 h′ j t u)))

  -- The quota 3 is the first that can show something, and that is the answer on the left.
  at-three : (i j : ID) (l r t u : Tree A)
           → (look h (3 answers-within 3) (start h (choice i l r)) ≡ look h′ (3 answers-within 3) (start h′ (choice j t u)) → answer-of l ≡ answer-of t)
           × (answer-of l ≡ answer-of t → look h (3 answers-within 3) (start h (choice i l r)) ≡ look h′ (3 answers-within 3) (start h′ (choice j t u)))
  at-three i j l r t u = (λ e → same (answer-of l) (answer-of t) (cong fst (trans (sym (page-3 h i l r)) (trans e (page-3 h′ j t u)))))
                       , (λ e → trans (page-3 h i l r) (trans (cong (λ a → found-in a , cut) e) (sym (page-3 h′ j t u))))
    where
    first : List _ → Maybe _
    first []      = nothing
    first (v ∷ _) = just v
    first-found : (a : Maybe _) → first (found-in a) ≡ a
    first-found nothing  = refl
    first-found (just _) = refl
    same : (a b : Maybe _) → found-in a ≡ found-in b → a ≡ b
    same a b e = trans (sym (first-found a)) (trans (cong first e) (first-found b))

private
  -- A difference at 1 or 2 with a leaf is at the other of them too.
  other-one : {h h′ : Keeping} (x : SessionIn h A) (y : SessionIn h′ A) (b : Nat) → Alone {h = h} {h′} x y b
            → (look h (1 answers-within 1) x ≡ look h′ (1 answers-within 1) y → ⊥)
            → (look h (2 answers-within 2) x ≡ look h′ (2 answers-within 2) y → ⊥) → ⊥
  other-one x y zero          (_ , s) n₁ n₂ = n₁ (s 1 λ ())
  other-one x y (suc zero)    (_ , s) n₁ n₂ = n₂ (s 2 λ ())
  other-one x y (suc (suc b)) (_ , s) n₁ n₂ = n₁ (s 1 λ ())

not-before-3 : (h h′ : Keeping) (t t′ : Tree A) (b : Nat) → Alone {h = h} {h′} (start h t) (start h′ t′) b → 3 ≤ b
not-before-3 {A = A} h h′ t t′ b a with root-of t | root-of t′
... | leaf l , refl | leaf k , refl = ⊥-elim (two-leaves b a)
  where
  two-leaves : (b : Nat) → Alone {h = h} {h′} (start h (tree (leaf l))) (start h′ (tree (leaf k))) b → ⊥
  two-leaves zero    (n , _) = n (trans (page-0 h _) (sym (page-0 h′ _)))
  two-leaves (suc b) (n , s) = n (trans (leaf-page h l b) (trans (sym (leaf-page h l (suc b))) (trans (s (suc (suc b)) (next b)) (trans (leaf-page h′ k (suc b)) (sym (leaf-page h′ k b))))))
    where
    next : (b : Nat) → suc (suc b) ≡ suc b → ⊥
    next b e = never b (subst (suc b ≤_) (cong pred e) (≤-refl b))
      where
      pred : Nat → Nat
      pred zero    = zero
      pred (suc n) = n
      never : (n : Nat) → suc n ≤ n → ⊥
      never (suc n) l = never n l
... | leaf l , refl | branch j u v , refl = ⊥-elim (other-one (start h _) (start h′ _) b a (fst (leaf-apart h h′ l j u v)) (snd (leaf-apart h h′ l j u v)))
... | branch i l r , refl | leaf k , refl = ⊥-elim (other-one (start h _) (start h′ _) b a (λ e → fst (leaf-apart h′ h k i l r) (sym e)) (λ e → snd (leaf-apart h′ h k i l r) (sym e)))
... | branch i l r , refl | branch j u v , refl = by b a
  where
  by : (b : Nat) → Alone {h = h} {h′} (start h (choice i l r)) (start h′ (choice j u v)) b → 3 ≤ b
  by zero                (n , _) = ⊥-elim (n (trans (page-0 h _) (sym (page-0 h′ _))))
  by (suc zero)          (n , _) = ⊥-elim (n (trans (page-1 h i l r) (sym (page-1 h′ j u v))))
  by (suc (suc zero))    (n , _) = ⊥-elim (n (trans (page-2 h i l r) (sym (page-2 h′ j u v))))
  by (suc (suc (suc b))) _       = tt

------------------------------------------------------------------------
-- Cost and completion on their own

-- At quota 1 a failure and a choice cost the same and have no answer. Only completion differs.
only-completion : (h h′ : Keeping) (i : ID) (l r : Tree A)
                → (look-counted h (1 answers-within 1) (start h fail) ≡ reply [] exhausted 1) × (look-counted h′ (1 answers-within 1) (start h′ (choice i l r)) ≡ reply [] cut 1)
only-completion {A = A} h h′ i l r = trans (look-counted-is h 1 1 1 (start h (fail {A = A})) tt) (cong (λ t → reply-of (read 1 1 t)) (leaf-notes h {A = A} nothing 0))
                           , trans (look-counted-is h′ 1 1 1 _ tt) (cong (λ t → reply-of (read 1 1 t)) (notes-1 h′ i l r))

-- From quota 2 on the cost tells them apart, also where answers and completion are the same.
cost-apart : (h h′ : Keeping) (a : Maybe A) (i : ID) (l r : Tree A) (k w : Nat)
           → Reply.cost (look-counted h (suc k answers-within suc (suc w)) (start h (tree (leaf a)))) ≡ Reply.cost (look-counted h′ (suc k answers-within suc (suc w)) (start h′ (choice i l r))) → ⊥
cost-apart h h′ a i l r k w e = one-many (trans (sym one) (trans e many))
  where
  n = suc (suc w)
  one : Reply.cost (look-counted h (suc k answers-within n) (start h (tree (leaf a)))) ≡ 1
  one = trans (cong Reply.cost (look-counted-is h n (suc k) n _ (≤-refl w))) (trans (cong (λ t → made (read (suc k) n t)) (leaf-notes h a (suc w))) (by a k))
    where
    by : (a : Maybe _) (k : Nat) → made (read (suc k) n (note a ended)) ≡ 1
    by nothing  k       = refl
    by (just _) zero    = refl
    by (just _) (suc k) = refl
  many : Reply.cost (look-counted h′ (suc k answers-within n) (start h′ (choice i l r))) ≡ suc (suc (made (read (suc k) w (CA23C.Trace.trace w (both-sides h′ i l r)))))
  many = trans (cong Reply.cost (look-counted-is h′ n (suc k) n _ (≤-refl w))) (cong (λ t → made (read (suc k) n t)) (after-two h′ i l r w))
  one-many : {m : Nat} → 1 ≡ suc (suc m) → ⊥
  one-many ()
