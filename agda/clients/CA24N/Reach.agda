{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24N, how much of the second tree has to be read for the key. CA22K cuts a tree down to
-- what a search from the caller's decisions can reach with the whole limit. Every search that
-- starts at a success of the first tree stays within that part, though it has decided more: each of
-- its decisions was paid for. So the keys beyond needn't be known, and a small limit under a
-- large tree stays cheap.
module CA24N.Reach where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Link.States using (sameID-true)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA13I.Keys using (known)
open import CA13I.Replay using (trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair)
open import CA22K.Condition using (trimmed ; trimmedC ; walk-ret)
open import CA22K.Tests using (distinct)
open import CA24N.Reuse

private variable
  A B C X : Set

------------------------------------------------------------------------
-- A state that has decided more than another, at most `k` keys

fill : Maybe Bool → Maybe Bool → Maybe Bool
fill (just b) _ = just b
fill nothing  m = m

size : List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

Ahead : Decisions → Decisions → Nat → Set
Ahead δ ε k = Σ Decisions λ more → (size more ≤ k) × ((j : ID) → decided j ε ≡ fill (decided j δ) (decided j more))

private
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  same→equal : (i j : ID) → sameID i j ≡ true → i ≡ j
  same→equal i j e = sameID-true i j e

  self : (i : ID) → sameID i i ≡ true
  self []          = refl
  self (false ∷ i) = self i
  self (true ∷ i)  = self i

  without : ID → Decisions → Decisions
  withoutB : Bool → ID → ID → Bool → Decisions → Decisions
  without i []            = []
  without i ((j , b) ∷ δ) = withoutB (sameID i j) i j b δ
  withoutB true  i j b δ = without i δ
  withoutB false i j b δ = (j , b) ∷ without i δ

  up : (a b : Nat) → a ≤ b → a ≤ suc b
  up zero    b       p = tt
  up (suc a) (suc b) p = up a b p

  without-less : (i : ID) (δ : Decisions) → size (without i δ) ≤ size δ
  without-less i []            = tt
  without-less i ((j , b) ∷ δ) = by (sameID i j)
    where
    by : (c : Bool) → size (withoutB c i j b δ) ≤ suc (size δ)
    by true  = up (size (without i δ)) (size δ) (without-less i δ)
    by false = without-less i δ

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  -- Taking away a key that is there makes the list shorter.
  without-one : (i : ID) (δ : Decisions) (b : Bool) → decided i δ ≡ just b → suc (size (without i δ)) ≤ size δ
  without-one i []            b ()
  without-one i ((j , c) ∷ δ) b e = by (sameID i j) (trans (sym (decided-newest j c δ i)) e)
    where
    by : (s : Bool) → newest s c (decided i δ) ≡ just b → size (withoutB s i j c δ) ≤ size δ
    by true  _ = without-less i δ
    by false e = without-one i δ b e

  others-stay : (i j : ID) (δ : Decisions) → sameID j i ≡ false → decided j (without i δ) ≡ decided j δ
  others-stay i j []            no = refl
  others-stay i j ((k , c) ∷ δ) no = by (sameID i k) refl
    where
    by : (s : Bool) → sameID i k ≡ s → decided j (withoutB s i k c δ) ≡ decided j ((k , c) ∷ δ)
    by true  e = trans (others-stay i j δ no) (sym (trans (decided-newest k c δ j) (cong (λ s → newest s c (decided j δ)) (subst (λ k → sameID j k ≡ false) (same→equal i k e) no))))
    by false e = trans (decided-newest k c (without i δ) j) (trans (cong (newest (sameID j k) c) (others-stay i j δ no)) (sym (decided-newest k c δ j)))

  none-there : (m l : Maybe Bool) → fill m l ≡ nothing → (m ≡ nothing) × (l ≡ nothing)
  none-there (just b) l ()
  none-there nothing  l e = refl , e

  -- Both decide one more key alike.
  both-more : {δ ε : Decisions} {k : Nat} (i : ID) (b : Bool) → Ahead δ ε k → Ahead ((i , b) ∷ δ) ((i , b) ∷ ε) k
  both-more {δ} {ε} i b (more , p , same) = more , p , λ j → trans (decided-newest i b ε j) (trans (by j (sameID j i)) (cong (λ m → fill m (decided j more)) (sym (decided-newest i b δ j))))
    where
    by : (j : ID) (s : Bool) → newest s b (decided j ε) ≡ fill (newest s b (decided j δ)) (decided j more)
    by j true  = refl
    by j false = same j

  -- The one that is behind decides a key that the other has decided.
  catches-up : {δ ε : Decisions} {k : Nat} (i : ID) (b : Bool) → Ahead δ ε (suc k) → decided i δ ≡ nothing → decided i ε ≡ just b → Ahead ((i , b) ∷ δ) ε k
  catches-up {δ} {ε} {k} i b (more , p , same) o d = without i more , ≤-trans (suc (size (without i more))) (size more) (suc k) (without-one i more b found) p ,
    λ j → by j (sameID j i) refl
    where
    found : decided i more ≡ just b
    found = trans (cong (λ m → fill m (decided i more)) (sym o)) (trans (sym (same i)) d)
    by : (j : ID) (s : Bool) → sameID j i ≡ s → decided j ε ≡ fill (decided j ((i , b) ∷ δ)) (decided j (without i more))
    by j true  e = trans (cong (λ j → decided j ε) (same→equal j i e)) (trans d (cong (λ m → fill m (decided j (without i more))) (sym (trans (decided-newest i b δ j) (cong (λ s → newest s b (decided j δ)) e)))))
    by j false e = trans (same j) (trans (cong (fill (decided j δ)) (sym (others-stay i j more e)))
      (cong (λ m → fill m (decided j (without i more))) (sym (trans (decided-newest i b δ j) (cong (λ s → newest s b (decided j δ)) e)))))

  -- The one that is ahead decides an open key.
  one-more : {δ ε : Decisions} {k : Nat} (i : ID) (b : Bool) → Ahead δ ε k → decided i ε ≡ nothing → Ahead δ ((i , b) ∷ ε) (suc k)
  one-more {δ} {ε} i b (more , p , same) o = (i , b) ∷ more , p , λ j → by j (sameID j i) refl
    where
    by : (j : ID) (s : Bool) → sameID j i ≡ s → decided j ((i , b) ∷ ε) ≡ fill (decided j δ) (decided j ((i , b) ∷ more))
    by j s e = trans (trans (decided-newest i b ε j) (cong (λ s → newest s b (decided j ε)) e)) (trans (go s e) (cong (fill (decided j δ)) (sym (trans (decided-newest i b more j) (cong (λ s → newest s b (decided j more)) e)))))
      where
      go : (s : Bool) → sameID j i ≡ s → newest s b (decided j ε) ≡ fill (decided j δ) (newest s b (decided j more))
      go true  e = cong (λ m → fill m (just b)) (sym (trans (cong (λ j → decided j δ) (same→equal j i e)) (fst (none-there (decided i δ) (decided i more) (trans (sym (same i)) o)))))
      go false e = same j

------------------------------------------------------------------------
-- A search with less fuel that is ahead by no more than that stays in the part that is kept.

within  : (h : Worker B C) (u : Tree B) (n m k : Nat) (own δ ε : Decisions) → k + m ≤ n → Ahead δ ε k → walk h m own ε (trimmed n δ u) ≡ walk h m own ε u
within h (ret b)        n m k own δ ε p a = refl
within {B = B} h (choice i l r) n m k own δ ε p a = go (decided i δ) (decided i ε) refl refl n m k p a
  where
  at : (d : Maybe Bool) → decided i ε ≡ d → (m : Nat) (x y : Tree B) → walkC h (decided i ε) m own ε i x y ≡ walkC h d m own ε i x y
  at d q m x y = cong (λ d → walkC h d m own ε i x y) q
  known-one : (b : Bool) (k : Nat) → decided i δ ≡ just b → Ahead δ ε k → decided i ε ≡ just b
  known-one b k q (more , _ , same) = trans (same i) (cong (λ m → fill m (decided i more)) q)
  paid : (b : Bool) (k : Nat) → decided i δ ≡ nothing → decided i ε ≡ just b → Ahead δ ε k → suc zero ≤ k
  paid b k o d (more , p , same) = ≤-trans 1 (size more) k (not-empty more (trans (cong (λ m → fill m (decided i more)) (sym o)) (trans (sym (same i)) d))) p
    where
    not-empty : (xs : Decisions) → decided i xs ≡ just b → 1 ≤ size xs
    not-empty []       ()
    not-empty (_ ∷ xs) e = tt
  go : (d e : Maybe Bool) → decided i δ ≡ d → decided i ε ≡ e → (n m k : Nat) → k + m ≤ n → Ahead δ ε k → walk h m own ε (trimmedC d n δ i l r) ≡ walkC h (decided i ε) m own ε i l r
  go (just false) _ q _ n m k p a = trans (at (just false) (known-one false k q a) m _ _) (trans (within h l n m k own δ ε p a) (sym (at (just false) (known-one false k q a) m l r)))
  go (just true)  _ q _ n m k p a = trans (at (just true) (known-one true k q a) m _ _) (trans (within h r n m k own δ ε p a) (sym (at (just true) (known-one true k q a) m l r)))
  go nothing (just b) q d n m zero p a = ⊥-elim (paid b zero q d a)
  go nothing (just b) q d zero m (suc k) () a
  go nothing (just false) q d (suc n) m (suc k) p a = trans (at (just false) d m _ _) (trans (within h l n m k own ((i , false) ∷ δ) ε p (catches-up {δ} {ε} {k} i false a q d)) (sym (at (just false) d m l r)))
  go nothing (just true)  q d (suc n) m (suc k) p a = trans (at (just true) d m _ _) (trans (within h r n m k own ((i , true) ∷ δ) ε p (catches-up {δ} {ε} {k} i true a q d)) (sym (at (just true) d m l r)))
  go nothing nothing q d zero zero k p a = trans (at nothing d zero _ _) (sym (at nothing d zero l r))
  go nothing nothing q d (suc n) zero k p a = trans (at nothing d zero _ _) (sym (at nothing d zero l r))
  go nothing nothing q d zero (suc m) k p a = ⊥-elim (subst (λ x → x ≤ 0) (+-suc k m) p)
  go nothing nothing q d (suc n) (suc m) k p a = trans (at nothing d (suc m) _ _) (trans (joined
      (within h l n m k _ ((i , false) ∷ δ) ((i , false) ∷ ε) (subst (λ x → x ≤ suc n) (+-suc k m) p) (both-more i false a))
      (within h r n m k _ ((i , true) ∷ δ) ((i , true) ∷ ε) (subst (λ x → x ≤ suc n) (+-suc k m) p) (both-more i true a))) (sym (at nothing d (suc m) l r)))
within h fail           n m k own δ ε p a = refl

------------------------------------------------------------------------
-- So the pair may be searched with the kept part in the place of the second tree.

module _ (h : Worker (A × B) C) (n₀ : Nat) (δ : Decisions) (u : Tree B) where

  private
    v = trimmed n₀ δ u

    along  : (n k : Nat) (own ε : Decisions) (t : Tree A) → k + n ≤ n₀ → Ahead δ ε k → walk h n own ε (pair t v) ≡ walk h n own ε (pair t u)
    alongC : (d : Maybe Bool) (n k : Nat) (own ε : Decisions) (i : ID) (t t′ : Tree A) → decided i ε ≡ d → k + n ≤ n₀ → Ahead δ ε k
           → walkC h d n own ε i (pair t v) (pair t′ v) ≡ walkC h d n own ε i (pair t u) (pair t′ u)
    along n k own ε (ret a)         p e = trans (sym (walk-ret (a ,_) h n own ε v)) (trans (within (λ m o b → h m o (a , b)) u n₀ n k own δ ε p e) (walk-ret (a ,_) h n own ε u))
    along n k own ε (choice i t t′) p e = alongC (decided i ε) n k own ε i t t′ refl p e
    along n k own ε fail            p e = refl
    alongC (just false) n       k own ε i t t′ q p e = along n k own ε t p e
    alongC (just true)  n       k own ε i t t′ q p e = along n k own ε t′ p e
    alongC nothing      zero    k own ε i t t′ q p e = refl
    alongC nothing      (suc n) k own ε i t t′ q p e = joined
      (along n (suc k) _ ((i , false) ∷ ε) t (subst (λ x → x ≤ n₀) (+-suc k n) p) (one-more {δ} {ε} {k} i false e q))
      (along n (suc k) _ ((i , true) ∷ ε) t′ (subst (λ x → x ≤ n₀) (+-suc k n) p) (one-more {δ} {ε} {k} i true e q))

  kept-part : (t : Tree A) → walk h n₀ [] δ (pair t v) ≡ walk h n₀ [] δ (pair t u)
  kept-part t = along n₀ 0 [] δ t (≤-refl n₀) ([] , tt , λ j → fills (decided j δ))
    where
    fills : (m : Maybe Bool) → m ≡ fill m nothing
    fills (just _) = refl
    fills nothing  = refl

------------------------------------------------------------------------
-- The two clients to use: the keys are those of the reachable part, collected once.

module Reached {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) where
  open Products {A} {B} f use h

  in-scope : Nat → Decisions → Tree A → Tree B → Outcome C
  in-scope n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → by-scope (λ i → known i ks) n δ t v

  from-store : (Nat → Nat → Bool) → Nat → Nat → Decisions → Tree A → Tree B → {R : Set} → (Outcome C → Store → R) → R
  from-store serves room n δ t u next = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → by-store (λ i → known i ks) serves room n δ t v next

  module _ (fits : Fits) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

    in-scope-right : in-scope n δ t u ≡ walk h n [] δ (pair t u)
    in-scope-right = trans (by-scope-right fits (its-keys v) t v (its-keys-notes v) n δ) (kept-part h n δ u t)
      where v = trimmed n δ u

    from-store-right : (serves : Nat → Nat → Bool) → Enough serves → (room : Nat) → from-store serves room n δ t u (λ o _ → o) ≡ walk h n [] δ (pair t u)
    from-store-right serves enough room = trans (by-store-right fits (its-keys v) serves room t v (its-keys-notes v) enough n δ) (kept-part h n δ u t)
      where v = trimmed n δ u

module Reached-pairs {A B : Set} = Reached {A} {B} (λ _ b → b) (λ _ a _ b → a , b) values
module Reached-traces {A B : Set} = Reached {A} {B} (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

-- For all pairs of trees, all fuel and all decisions of the caller, without a premise
module _ (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

  scope-search : Reached-pairs.in-scope n δ t u ≡ search n δ (pair t u)
  scope-search = trans (Reached-pairs.in-scope-right (λ _ _ _ _ _ → refl) t u n δ) (walk-search n [] δ (pair t u))

  scope-traced : Reached-traces.in-scope n δ t u ≡ traced n δ (pair t u)
  scope-traced = trans (Reached-traces.in-scope-right (λ _ _ _ _ _ → refl) t u n δ) (walk-traced n δ (pair t u))

  module _ (serves : Nat → Nat → Bool) (enough : (m n : Nat) → serves m n ≡ true → m ≤ n) (room : Nat) where

    store-search : Reached-pairs.from-store serves room n δ t u (λ o _ → o) ≡ search n δ (pair t u)
    store-search = trans (Reached-pairs.from-store-right (λ _ _ _ _ _ → refl) t u n δ serves enough room) (walk-search n [] δ (pair t u))

    store-traced : Reached-traces.from-store serves room n δ t u (λ o _ → o) ≡ traced n δ (pair t u)
    store-traced = trans (Reached-traces.from-store-right (λ _ _ _ _ _ → refl) t u n δ serves enough room) (walk-traced n δ (pair t u))
