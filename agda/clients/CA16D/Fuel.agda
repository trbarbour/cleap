{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16D, part 3. Fuel. Two derivations that end with the same decisions, as far as
-- lookups can tell, have the same price, whatever the order in which they made them. So
-- a comparison by lookups settles which answers a search with fuel returns. It doesn't
-- settle their order.
module CA16D.Fuel where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow
open import CA11E.Price using (price; priceC; ≤-antisym)
open import CA13G.Same

private variable
  A B : Set

size : Decisions → Nat
size []      = 0
size (_ ∷ δ) = suc (size δ)

------------------------------------------------------------------------
-- The price is the number of decisions that were added

private
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)
  before : Nat → Nat
  before zero    = zero
  before (suc n) = n
  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)
  cancel : (k m n : Nat) → m + k ≡ n + k → m ≡ n
  cancel zero    m n e = trans (sym (+-zero m)) (trans e (+-zero n))
  cancel (suc k) m n e = cancel k m n (cong before (trans (sym (+-suc m k)) (trans e (+-suc n k))))

sized  : {v : A} (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → size (final δ t d) ≡ price δ t d + size δ
sizedC : {v : A} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v) → size (finalC m δ i l r d) ≡ priceC m δ i l r d + size δ
sized δ (ret _)        d = refl
sized δ (choice i l r) d = sizedC (decided i δ) δ i l r d
sizedC (just false) δ i l r d       = sized δ l d
sizedC (just true)  δ i l r d       = sized δ r d
sizedC nothing      δ i l r (inl d) = trans (sized _ l d) (+-suc (price _ l d) (size δ))
sizedC nothing      δ i l r (inr d) = trans (sized _ r d) (+-suc (price _ r d) (size δ))

-- From no decisions the price is the length of the list at the end.
sized-whole : {v : A} (t : Tree A) (d : Derivation [] t v) → size (final [] t d) ≡ price [] t d
sized-whole t d = trans (sized [] t d) (+-zero (price [] t d))

same-size : {v : A} {w : B} (δ : Decisions) (t : Tree A) (u : Tree B) (d : Derivation δ t v) (c : Derivation δ u w)
          → size (final δ t d) ≡ size (final δ u c) → price δ t d ≡ price δ u c
same-size δ t u d c e = cancel (size δ) _ _ (trans (sym (sized δ t d)) (trans e (sized δ u c)))

------------------------------------------------------------------------
-- A derivation adds each identity once

data Grown (δ : Decisions) : Decisions → Set where
  start : Grown δ δ
  add   : {ω : Decisions} (i : ID) (b : Bool) → decided i ω ≡ nothing → Grown δ ω → Grown δ ((i , b) ∷ ω)

private
  -- To begin with one decision more.
  one-more : {δ ω : Decisions} (i : ID) (b : Bool) → decided i δ ≡ nothing → Grown ((i , b) ∷ δ) ω → Grown δ ω
  one-more i b n start         = add i b n start
  one-more i b n (add j c m g) = add j c m (one-more i b n g)

grown  : {v : A} (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → Grown δ (final δ t d)
grownC : {v : A} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ m → (d : DerivationC m δ i l r v) → Grown δ (finalC m δ i l r d)
grown δ (ret _)        d = start
grown δ (choice i l r) d = grownC (decided i δ) δ i l r refl d
grownC (just false) δ i l r e d       = grown δ l d
grownC (just true)  δ i l r e d       = grown δ r d
grownC nothing      δ i l r e (inl d) = one-more i false e (grown _ l d)
grownC nothing      δ i l r e (inr d) = one-more i true e (grown _ r d)

private
  -- `ω` with its decision at `i` taken out.
  record Without (δ ω : Decisions) (i : ID) : Set where
    constructor without
    field
      rest    : Decisions
      still   : Grown δ rest
      smaller : size ω ≡ suc (size rest)
      others  : (j : ID) → (j ≡ i → ⊥) → decided j rest ≡ decided j ω
      gone    : decided i rest ≡ nothing

  take-out : {δ ω : Decisions} (i : ID) (b : Bool) → decided i δ ≡ nothing → decided i ω ≡ just b → Grown δ ω → Without δ ω i
  take-out i b n e start = ⊥-elim (nothing≢just (trans (sym n) e))
  take-out i b n e (add {ω} j c m g) with same-id i j
  ... | yes refl = without ω g refl (λ k k≢i → sym (decided-other k j c ω k≢i)) m
  ... | no i≢j   = let without ρ g′ s o h = take-out i b n (trans (sym (decided-other i j c ω i≢j)) e) g in
    without ((j , c) ∷ ρ) (add j c (trans (o j λ j≡i → i≢j (sym j≡i)) m) g′) (cong suc s) (step ρ o) (trans (decided-other i j c ρ i≢j) h)
    where
    step : (ρ : Decisions) → ((k : ID) → (k ≡ i → ⊥) → decided k ρ ≡ decided k ω) → (k : ID) → (k ≡ i → ⊥) → decided k ((j , c) ∷ ρ) ≡ decided k ((j , c) ∷ ω)
    step ρ o k k≢i with sameID k j
    ... | true  = refl
    ... | false = o k k≢i

  size-grows : {δ ω : Decisions} → Grown δ ω → size δ ≤ size ω
  size-grows {δ} start     = ≤-refl (size δ)
  size-grows {δ} (add {ω} _ _ _ g) = ≤-suc (size δ) (size ω) (size-grows g)

  keeps : {δ ω : Decisions} → Grown δ ω → Into δ ω
  keeps start i b e = e
  keeps {δ} (add {ω} j c n g) = into-trans δ ω ((j , c) ∷ ω) (keeps g) (into-new ω j c n)

  clear : {δ ω : Decisions} (i : ID) → Into δ ω → decided i ω ≡ nothing → decided i δ ≡ nothing
  clear {δ} {ω} i f n = look (decided i δ) refl
    where
    look : (m : Maybe Bool) → decided i δ ≡ m → decided i δ ≡ nothing
    look nothing  e = e
    look (just b) e = ⊥-elim (nothing≢just (trans (sym n) (f i b e)))

-- What keeps more has at least as many.
at-least : {δ ω ω′ : Decisions} → Grown δ ω → Grown δ ω′ → Into ω ω′ → size ω ≤ size ω′
at-least start g′ f = size-grows g′
at-least {δ} {_} {ω′} (add {ω} i b n g) g′ f = subst (λ s → suc (size ω) ≤ s) (sym (Without.smaller w)) (at-least g (Without.still w) kept)
  where
  w : Without δ ω′ i
  w = take-out i b (clear {δ} {ω} i (keeps g) n) (f i b (decided-here i b ω)) g′
  kept : Into ω (Without.rest w)
  kept j c e = trans (Without.others w j j≢i) (f j c (trans (decided-other j i b ω j≢i) e))
    where
    j≢i : j ≡ i → ⊥
    j≢i refl = nothing≢just (trans (sym n) e)

------------------------------------------------------------------------
-- The two results

-- By equal lists.
same-price : {δ : Decisions} {t : Tree A} {v : A} {u : Tree B} {w : B} (s : δ ⊢ (t , v) ≋ (u , w)) (d : Derivation δ t v) → price δ t d ≡ price δ u (to (ways s) d)
same-price {δ = δ} {t} {u = u} s d = same-size δ t u d _ (cong size (ends s d))

-- By lookups alone.
same-price-≈ : {δ : Decisions} {t : Tree A} {v : A} {u : Tree B} {w : B} (c : Corresponds δ t v u w) (d : Derivation δ t v) → price δ t d ≡ price δ u (to (fst c) d)
same-price-≈ {δ = δ} {t} {u = u} (c , k) d = same-size δ t u d (to c d) (≤-antisym _ _
  (at-least (grown δ t d) (grown δ u (to c d)) λ i b e → trans (sym (k d i)) e)
  (at-least (grown δ u (to c d)) (grown δ t d) λ i b e → trans (k d i) e))
