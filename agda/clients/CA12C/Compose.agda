{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12C: the price of a sequence. The maps are those of CA10G. The sequence
-- costs what its first part costs and what the second costs FROM THE STATE THAT THE
-- FIRST LEFT. If the second part begins again from the common start, it pays once
-- more for each key that both decide. All equations add, so none can cut off at 0.
module CA12C.Compose where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.Follow using (final; finalC; final-keeps; into-more)
open import Link.States using (Into; decided-here; decided-other; false≢true; nothing≢just; no-turn)
open import CA10G.Sequence
open import CA11E.Price
open import CA12C.Support

private
  +-zero : (a : Nat) → a + zero ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  ≤-more : (a b : Nat) → a ≤ (a + b)
  ≤-more zero    b = tt
  ≤-more (suc a) b = ≤-more a b

  +-keeps-≤ : (a b c : Nat) → a ≤ b → (a + c) ≤ (b + c)
  +-keeps-≤ zero    zero    c p = ≤-refl c
  +-keeps-≤ zero    (suc b) c p = ≤-suc c (b + c) (+-keeps-≤ zero b c tt)
  +-keeps-≤ (suc a) (suc b) c p = +-keeps-≤ a b c p

  +-drops-≤ : (a b c : Nat) → (a + c) ≤ (b + c) → a ≤ b
  +-drops-≤ a b zero    p = subst (_≤ b) (+-zero a) (subst (a + zero ≤_) (+-zero b) p)
  +-drops-≤ a b (suc c) p = +-drops-≤ a b c (subst (_≤ suc (b + c)) (+-suc a c) (subst (a + suc c ≤_) (+-suc b c) p))

------------------------------------------------------------------------
-- 1. Handing the decisions on

-- The keys of the sequence are those of its parts, one after the other.
then-support  : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} (p : Derivation δ (t >>=ᵀ k) z)
              → let a , d , q = to (then≅ δ t k) p in support δ (t >>=ᵀ k) p ≡ support δ t d ++ support (final δ t d) (k a) q
then-supportC : {A B : Set} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (k : A → Tree B) {z : B} (p : DerivationC m δ i (l >>=ᵀ k) (r >>=ᵀ k) z)
              → let a , d , q = to (then≅C m δ i l r k) p in supportC m δ i (l >>=ᵀ k) (r >>=ᵀ k) p ≡ supportC m δ i l r d ++ support (finalC m δ i l r d) (k a) q
then-support δ (ret a)        k p = refl
then-support δ fail           k ()
then-support δ (choice i l r) k p = then-supportC (decided i δ) δ i l r k p
then-supportC (just false) δ i l r k p       = then-support δ l k p
then-supportC (just true)  δ i l r k p       = then-support δ r k p
then-supportC nothing      δ i l r k (inl p) = cong (i ∷_) (then-support _ l k p)
then-supportC nothing      δ i l r k (inr p) = cong (i ∷_) (then-support _ r k p)

-- So the prices add.
then-price : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} (p : Derivation δ (t >>=ᵀ k) z)
           → let a , d , q = to (then≅ δ t k) p in price δ (t >>=ᵀ k) p ≡ price δ t d + price (final δ t d) (k a) q
then-price δ t k p = let a , d , q = to (then≅ δ t k) p in
  trans (price-size δ (t >>=ᵀ k) p) (trans (cong size (then-support δ t k p)) (trans (size-++ (support δ t d) _)
    (trans (cong (_+ size (support (final δ t d) (k a) q)) (sym (price-size δ t d))) (cong (price δ t d +_) (sym (price-size (final δ t d) (k a) q))))))

------------------------------------------------------------------------
-- 2. Beginning again with fewer decisions

free : Maybe Bool → Bool
free nothing  = true
free (just _) = false

unset set : Decisions → ID → Bool
unset θ i = free (decided i θ)
set θ i = flip (unset θ i)

private
  unset-nothing : (θ : Decisions) (i : ID) → decided i θ ≡ nothing → unset θ i ≡ true
  unset-nothing θ i e with decided i θ
  ... | nothing = refl
  ... | just _  = ⊥-elim (nothing≢just (sym e))

  unset-just : (θ : Decisions) (i : ID) {b : Bool} → decided i θ ≡ just b → unset θ i ≡ false
  unset-just θ i e with decided i θ
  ... | nothing = ⊥-elim (nothing≢just e)
  ... | just _  = refl

  set-just : (θ : Decisions) (i : ID) → set θ i ≡ true → Σ Bool λ b → decided i θ ≡ just b
  set-just θ i e with decided i θ
  ... | nothing = ⊥-elim (false≢true e)
  ... | just b  = b , refl

private
  left-out : (i : ID) {b : Bool} → b ≡ false → (xs : List ID) → xs ≡ put b i xs
  left-out i refl xs = refl

  put-in : (i : ID) {b : Bool} → b ≡ true → (xs : List ID) → i ∷ xs ≡ put b i xs
  put-in i refl xs = refl

-- From `θ` a part decides those of its keys that `θ` has open, in the same order. The
-- only premise is that `θ` keeps `δ`; the map itself needs it already.
restart-support  : {B : Set} (δ θ : Decisions) (u : Tree B) {z : B} (f : Into δ θ) (q : Derivation θ u z)
                 → support θ u q ≡ sift (unset θ) (support δ u (fst (to (restart≅ δ θ u f) q)))
restart-supportC : {B : Set} (m n : Maybe Bool) (δ θ : Decisions) (i : ID) (l r : Tree B) {z : B} (a : decided i δ ≡ m) (b : decided i θ ≡ n)
                 → (f : Into δ θ) (q : DerivationC n θ i l r z)
                 → supportC n θ i l r q ≡ sift (unset θ) (supportC m δ i l r (fst (to (restart≅C m n δ θ i l r a b f) q)))
restart-support δ θ (ret w)        f q = refl
restart-support δ θ (choice i l r) f q = restart-supportC (decided i δ) (decided i θ) δ θ i l r refl refl f q
restart-supportC (just false) (just false) δ θ i l r a b f q = restart-support δ θ l f q
restart-supportC (just true)  (just true)  δ θ i l r a b f q = restart-support δ θ r f q
restart-supportC (just false) (just true)  δ θ i l r a b f q = no-turn {ω = θ} i (f i false a) b
restart-supportC (just true)  (just false) δ θ i l r a b f q = no-turn {ω = θ} i b (f i true a)
restart-supportC (just x)     nothing      δ θ i l r a b f q = ⊥-elim (nothing≢just (trans (sym b) (f i x a)))
restart-supportC nothing      (just false) δ θ i l r a b f q = trans (restart-support ((i , false) ∷ δ) θ l (into-more δ θ i false f b) q) (left-out i (unset-just θ i b) _)
restart-supportC nothing      (just true)  δ θ i l r a b f q = trans (restart-support ((i , true) ∷ δ) θ r (into-more δ θ i true f b) q) (left-out i (unset-just θ i b) _)
restart-supportC {B} nothing  nothing      δ θ i l r {z} a b f = λ { (inl q) → half false l _ q ; (inr q) → half true r _ q }
  where
  half : (x : Bool) (u : Tree B) (g : Into ((i , x) ∷ δ) ((i , x) ∷ θ)) (q : Derivation ((i , x) ∷ θ) u z)
       → (i ∷ support ((i , x) ∷ θ) u q) ≡ put (unset θ i) i (sift (unset θ) (support ((i , x) ∷ δ) u (fst (to (restart≅ ((i , x) ∷ δ) ((i , x) ∷ θ) u g) q))))
  half x u g q = trans (cong (i ∷_) (trans (restart-support _ _ u g q) (sift-cong _ _ (support ((i , x) ∷ δ) u e) λ j m →
      cong free (decided-other j i x θ λ s →
        nothing≢just (trans (sym (support-new _ u e j m)) (subst (λ j → decided j ((i , x) ∷ δ) ≡ just x) (sym s) (decided-here i x δ)))))))
    (put-in i (unset-nothing θ i b) (sift (unset θ) (support ((i , x) ∷ δ) u e)))
    where e = fst (to (restart≅ ((i , x) ∷ δ) ((i , x) ∷ θ) u g) q)

-- Begun again from `δ`, the part pays also for its keys that `θ` had decided.
restart-price : {B : Set} (δ θ : Decisions) (u : Tree B) {z : B} (f : Into δ θ) (q : Derivation θ u z)
              → let e = fst (to (restart≅ δ θ u f) q) in price θ u q + size (sift (set θ) (support δ u e)) ≡ price δ u e
restart-price δ θ u f q = let e = fst (to (restart≅ δ θ u f) q) in
  trans (cong (_+ size (sift (set θ) (support δ u e))) (trans (price-size θ u q) (cong size (restart-support δ θ u f q))))
  (trans (sift-size (unset θ) (support δ u e)) (sym (price-size δ u e)))

------------------------------------------------------------------------
-- 3. The sequence, with both parts begun at the common start

module _ {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} where

  -- The keys that both parts decide: from the two supports alone.
  repeats : Dependent δ t k z → List ID
  repeats (a , d , e , _) = shared (support δ t d) (support δ (k a) e)

  split-price : Dependent δ t k z → Nat
  split-price (a , d , e , _) = price δ t d + price δ (k a) e

  private
    repeats-size : (a : A) (d : Derivation δ t a) (e : Derivation δ (k a) z)
                 → size (sift (set (final δ t d)) (support δ (k a) e)) ≡ size (shared (support δ t d) (support δ (k a) e))
    repeats-size a d e = size-same _ _ (sift-once _ E (support-once δ (k a) e)) (sift-once _ D (support-once δ t d))
      (λ i m → let x , s = sifted _ E i m ; b , h = set-just (final δ t d) i s in
        both-shared D E i (new-support δ t d i b (support-new δ (k a) e i x) h) x)
      (λ i m → let x , y = shared-both D E i m ; b , h = support-decided δ t d i x in
        sift-has _ E i y (cong flip (unset-just (final δ t d) i h)))
      where
      D = support δ t d
      E = support δ (k a) e

  -- Inclusion and exclusion, added up.
  sequence-price : (p : Derivation δ (t >>=ᵀ k) z) → let x = to (dependent≅ δ t k) p in price δ (t >>=ᵀ k) p + size (repeats x) ≡ split-price x
  sequence-price p = let a , d , q = to (then≅ δ t k) p ; e = fst (to (restart≅ δ (final δ t d) (k a) (final-keeps δ t d)) q) in
    trans (cong (_+ size (shared (support δ t d) (support δ (k a) e))) (then-price δ t k p))
    (trans (+-assoc (price δ t d) (price (final δ t d) (k a) q) _)
    (cong (price δ t d +_) (trans (cong (price (final δ t d) (k a) q +_) (sym (repeats-size a d e)))
      (restart-price δ (final δ t d) (k a) (final-keeps δ t d) q))))

  -- The same from the other end: any two parts that are compatible make one occurrence,
  -- and this is its price.
  pair-price : (x : Dependent δ t k z) → price δ (t >>=ᵀ k) (from (dependent≅ δ t k) x) + size (repeats x) ≡ split-price x
  pair-price x = subst (λ y → price δ (t >>=ᵀ k) (from (dependent≅ δ t k) x) + size (repeats y) ≡ split-price y)
    (to-from (dependent≅ δ t k) x) (sequence-price (from (dependent≅ δ t k) x))

  -- The keys of the sequence are the union of the two sets.
  union-in : (p : Derivation δ (t >>=ᵀ k) z) (i : ID) → let a , d , e , _ = to (dependent≅ δ t k) p in
             i ∈ support δ (t >>=ᵀ k) p → (i ∈ support δ t d) ⊎ (i ∈ support δ (k a) e)
  union-in p i m = let a , d , q = to (then≅ δ t k) p in later a d q (∈-++⁻ (support δ t d) (subst (i ∈_) (then-support δ t k p) m))
    where
    later : (a : A) (d : Derivation δ t a) (q : Derivation (final δ t d) (k a) z) → (i ∈ support δ t d) ⊎ (i ∈ support (final δ t d) (k a) q)
          → (i ∈ support δ t d) ⊎ (i ∈ support δ (k a) (fst (to (restart≅ δ (final δ t d) (k a) (final-keeps δ t d)) q)))
    later a d q (inl m) = inl m
    later a d q (inr m) = inr (fst (sifted _ _ i (subst (i ∈_) (restart-support δ (final δ t d) (k a) (final-keeps δ t d) q) m)))

  in-union : (p : Derivation δ (t >>=ᵀ k) z) (i : ID) → let a , d , e , _ = to (dependent≅ δ t k) p in
             (i ∈ support δ t d) ⊎ (i ∈ support δ (k a) e) → i ∈ support δ (t >>=ᵀ k) p
  in-union p i m = let a , d , q = to (then≅ δ t k) p in subst (i ∈_) (sym (then-support δ t k p)) (later a d q m)
    where
    later : (a : A) (d : Derivation δ t a) (q : Derivation (final δ t d) (k a) z)
          → (i ∈ support δ t d) ⊎ (i ∈ support δ (k a) (fst (to (restart≅ δ (final δ t d) (k a) (final-keeps δ t d)) q)))
          → i ∈ (support δ t d ++ support (final δ t d) (k a) q)
    later a d q (inl m) = ∈-++ˡ (support δ t d) m
    later a d q (inr m) = here (decided i (final δ t d)) refl
      where
      here : (n : Maybe Bool) → decided i (final δ t d) ≡ n → i ∈ (support δ t d ++ support (final δ t d) (k a) q)
      here (just b) h = ∈-++ˡ (support δ t d) (new-support δ t d i b (support-new δ (k a) _ i m) h)
      here nothing  h = ∈-++ʳ (support δ t d) (subst (i ∈_) (sym (restart-support δ (final δ t d) (k a) (final-keeps δ t d) q))
        (sift-has _ _ i m (unset-nothing (final δ t d) i h)))

  -- If no choice occurs in both trees, the prices simply add.
  apart-price : (p : Derivation δ (t >>=ᵀ k) z) → let x = to (dependent≅ δ t k) p in
                ((i : ID) → i occurs-in t → i occurs-in k (fst x) → ⊥) → price δ (t >>=ᵀ k) p ≡ split-price x
  apart-price p n = let x = to (dependent≅ δ t k) p in trans (sym (trans (cong (price δ (t >>=ᵀ k) p +_) (none x n)) (+-zero _))) (sequence-price p)
    where
    empty : (xs : List ID) → ((i : ID) → i ∈ xs → ⊥) → size xs ≡ zero
    empty []       f = refl
    empty (x ∷ xs) f = ⊥-elim (f x (inl refl))
    none : (x : Dependent δ t k z) → ((i : ID) → i occurs-in t → i occurs-in k (fst x) → ⊥) → size (repeats x) ≡ zero
    none (a , d , e , _) n = empty (shared (support δ t d) (support δ (k a) e)) λ i m →
      let y , w = shared-both (support δ t d) (support δ (k a) e) i m in n i (support-occurs δ t d i y) (support-occurs δ (k a) e i w)

  -- Always at least the first part, and at most both.
  price-bounds : (p : Derivation δ (t >>=ᵀ k) z) → let x = to (dependent≅ δ t k) p in
                 (price δ t (fst (snd x)) ≤ price δ (t >>=ᵀ k) p) × (price δ (t >>=ᵀ k) p ≤ split-price x)
  price-bounds p = let a , d , q = to (then≅ δ t k) p in
    subst (price δ t d ≤_) (sym (then-price δ t k p)) (≤-more (price δ t d) (price (final δ t d) (k a) q)) ,
    subst (price δ (t >>=ᵀ k) p ≤_) (sequence-price p) (≤-more (price δ (t >>=ᵀ k) p) (size (repeats (to (dependent≅ δ t k) p))))

  ----------------------------------------------------------------------
  -- What this says of the search: the occurrence is returned at fuel `f` exactly when
  -- `f` and the repeated keys together pay for both parts.

  Returned : Nat → Derivation δ (t >>=ᵀ k) z → Set
  Returned f p = Σ (z ∈ answers (search f δ (t >>=ᵀ k))) λ x → sound f δ (t >>=ᵀ k) x ≡ p

  returned→parts : (f : Nat) (p : Derivation δ (t >>=ᵀ k) z) → Returned f p → let x = to (dependent≅ δ t k) p in split-price x ≤ (f + size (repeats x))
  returned→parts f p r = subst (_≤ (f + size (repeats (to (dependent≅ δ t k) p)))) (sequence-price p)
    (+-keeps-≤ (price δ (t >>=ᵀ k) p) f _ (returned→paid (searched-priced δ (t >>=ᵀ k)) f p r))

  parts→returned : (f : Nat) (p : Derivation δ (t >>=ᵀ k) z) → let x = to (dependent≅ δ t k) p in split-price x ≤ (f + size (repeats x)) → Returned f p
  parts→returned f p h = bought f δ (t >>=ᵀ k) p
    (+-drops-≤ (price δ (t >>=ᵀ k) p) f _ (subst (_≤ (f + size (repeats (to (dependent≅ δ t k) p)))) (sym (sequence-price p)) h))
