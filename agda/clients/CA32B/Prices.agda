{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B: two programs `settled (minus t (x + M)) (pair x y)` whose prices M have the same
-- value for every y are searched alike, at every fuel and after ANY decisions. A price is any
-- sum of uses of `y`, and of products of such a price with a number. What the search returns isn't
-- said here. The arithmetic of section 4 is CA11H.Closed's, which keeps it private.
module CA32B.Prices where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Examples
open import Link.States using (decided-here; decided-other)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (next; Asks; followed; Reaches)
open import CA11H.Workload using (minusᴸ; lessᴸ; settledᴸ)
open import CA11H.Closed using (only-if)
open import CA19F.Queries using (_×ⁿ_; ×ᴸ)

------------------------------------------------------------------------
-- 1. More decisions than before, and none of them changed

Extends : Decisions → Decisions → Set
Extends δ δ′ = (i : ID) (d : Bool) → decided i δ ≡ just d → decided i δ′ ≡ just d

private
  one-more : (i : ID) (d : Bool) (δ : Decisions) → decided i δ ≡ nothing → Extends δ ((i , d) ∷ δ)
  one-more i d δ o j e h = trans (decided-other j i d δ λ { refl → absurd (trans (sym o) h) }) h
    where
    absurd : nothing ≡ just e → ⊥
    absurd ()

  still : (s : Supply) (m v : Nat) (δ δ′ : Decisions) → Extends δ δ′ → Reaches s m v δ → Reaches s m v δ′
  still s zero    v δ δ′ k r             = r
  still s (suc m) v δ δ′ k (inl (d , e)) = inl (k s false d , e)
  still s (suc m) v δ δ′ k (inr (d , r)) = inr (k s true d , still (next s) m v δ δ′ k r)

------------------------------------------------------------------------
-- 2. Two readers of one draw that agree on every number that it can be. The draw may be open,
-- decided, or decided in part. Both ask it at one place, and so the keys are aligned.

module _ {A : Set} (T T′ : Natᴸ → Tree A) (asks : Asks T) (asks′ : Asks T′) where

  Agree : (s : Supply) (m : Nat) (δ : Decisions) → Set
  Agree s m δ = (v f : Nat) (ε : Decisions) → Reaches s m v ε → Extends δ ε → search f ε (T (numᴸ v)) ≡ search f ε (T′ (numᴸ v))

  one-draw : (m : Nat) (s : Supply) (f : Nat) (δ : Decisions) → Agree s m δ
           → search f δ (T (upToᴸ s (numᴸ m))) ≡ search f δ (T′ (upToᴸ s (numᴸ m)))
  one-draw zero    s f δ h = h zero f δ refl λ _ _ e → e
  one-draw (suc m) s f δ h =
    trans (cong (search f δ) (asks s _ _)) (trans (split (decided s δ) refl f) (sym (cong (search f δ) (asks′ s _ _))))
    where
    l l′ r r′ : Tree A
    l  = T (numᴸ (suc m))
    l′ = T′ (numᴸ (suc m))
    r  = T (upToᴸ (next s) (numᴸ m))
    r′ = T′ (upToᴸ (next s) (numᴸ m))

    both-sides : {o o′ u u′ : Outcome A} → o ≡ o′ → u ≡ u′ → join o u ≡ join o′ u′
    both-sides refl refl = refl

    below : (f : Nat) (ε : Decisions) → decided s ε ≡ just true → Extends δ ε → search f ε r ≡ search f ε r′
    below f ε d k = one-draw m (next s) f ε λ v g ζ reach k′ → h v g ζ (inr (k′ s true d , reach)) λ i b e → k′ i b (k i b e)

    split : (d : Maybe Bool) → decided s δ ≡ d → (f : Nat) → searchC d f δ s l r ≡ searchC d f δ s l′ r′
    split (just false) e f       = h (suc m) f δ (inl (e , refl)) λ _ _ x → x
    split (just true)  e f       = below f δ e λ _ _ x → x
    split nothing      e zero    = refl
    split nothing      e (suc f) = both-sides
      (h (suc m) f _ (inl (decided-here s false δ , refl)) (one-more s false δ e))
      (below f _ (decided-here s true δ) (one-more s true δ e))

------------------------------------------------------------------------
-- 3. Prices. The supplies are those of the calls of `+` and `×ⁿ`.

data Price : Set where
  the-draw : Price
  add      : Supply → Price → Price → Price
  times    : Supply → Price → Nat → Price

value : Price → Nat → Nat
value the-draw      y = y
value (add _ M N)   y = value M y + value N y
value (times _ M q) y = value M y ×ⁿ q

lifted : Price → Natᴸ → Natᴸ
lifted the-draw      a = a
lifted (add s M N)   a = (s +ᴸ lifted M a) (lifted N a)
lifted (times s M q) a = ×ᴸ s (lifted M a) (numᴸ q)

private
  -- The same price with its first use of the draw set apart
  front : Price → Natᴸ → Natᴸ → Natᴸ
  front the-draw      e a = a
  front (add s M N)   e a = (s +ᴸ front M e a) (lifted N e)
  front (times s M q) e a = ×ᴸ s (front M e a) (numᴸ q)

  together : (M : Price) (e : Natᴸ) → front M e e ≡ lifted M e
  together the-draw      e = refl
  together (add s M N)   e = cong (λ a → (s +ᴸ a) (lifted N e)) (together M e)
  together (times s M q) e = cong (λ a → ×ᴸ s a (numᴸ q)) (together M e)

------------------------------------------------------------------------
-- 4. Arithmetic on lifted numbers. None of it depends on a supply.

  sucs : Nat → Natᴸ → Natᴸ
  sucs zero    a = a
  sucs (suc k) a = sucᴸ (sucs k a)

  plus : (k : Nat) (s : Supply) (a : Natᴸ) → (s +ᴸ numᴸ k) a ≡ sucs k a
  plus zero    s a = refl
  plus (suc k) s a = cong sucᴸ (plus k (left (left s)) a)

  sucs-sucs : (j k : Nat) (a : Natᴸ) → sucs j (sucs k a) ≡ sucs (j + k) a
  sucs-sucs zero    k a = refl
  sucs-sucs (suc j) k a = cong sucᴸ (sucs-sucs j k a)

  sucs-num : (j k : Nat) → sucs j (numᴸ k) ≡ numᴸ (j + k)
  sucs-num zero    k = refl
  sucs-num (suc j) k = cong sucᴸ (sucs-num j k)

  products : (k q : Nat) (s : Supply) → ×ᴸ s (numᴸ k) (numᴸ q) ≡ numᴸ (k ×ⁿ q)
  products zero    q s = refl
  products (suc k) q s = trans (cong (λ a → (left s +ᴸ a) (numᴸ q)) (products k q (left (left (right s)))))
    (trans (plus (k ×ⁿ q) (left s) (numᴸ q)) (sucs-num (k ×ⁿ q) q))

  -- What `minus` asks for below some successors, it asks for at the top.
  through : (k : Nat) (s : Supply) (m : Natᴸ) (i : ID) (l r : Natᴸ)
          → minusᴸ s m (sucs k (choiceᴺ i l r)) ≡ choiceᴺ i (minusᴸ s m (sucs k l)) (minusᴸ s m (sucs k r))
  through zero    s m i l r = refl
  through (suc k) s m i l r = cong (lessᴸ (left s)) (through k (left (left (right s))) m i l r)

  -- What is left of `t` after `k`: a number or a failure.
  remainder : Nat → Nat → Natᴸ
  remainder t       zero    = numᴸ t
  remainder zero    (suc k) = failᴺ
  remainder (suc t) (suc k) = remainder t k

  one-less : (t k : Nat) (s : Supply) → lessᴸ s (remainder t k) ≡ remainder t (suc k)
  one-less zero    zero    s = refl
  one-less (suc t) zero    s = refl
  one-less zero    (suc k) s = refl
  one-less (suc t) (suc k) s = one-less t k s

  subtracted : (t k : Nat) (s : Supply) → minusᴸ s (numᴸ t) (numᴸ k) ≡ remainder t k
  subtracted t zero    s = refl
  subtracted t (suc k) s = trans (cong (lessᴸ (left s)) (subtracted t k (left (left (right s))))) (one-less t k (left s))

  decides : (t k : Nat) (s : Supply) (p : Pairᴸ) (f : Nat) (δ : Decisions)
          → search f δ (observePair (settledᴸ s (remainder t k) p)) ≡ only-if t k (search f δ (observePair p))
  decides zero    zero    s p f δ = refl
  decides (suc t) zero    s p f δ = refl
  decides zero    (suc k) s p f δ = refl
  decides (suc t) (suc k) s p f δ = decides t k s p f δ

------------------------------------------------------------------------
-- 5. A price in a place that asks for its number, below any successors, asks for the draw.

  Strict : {A : Set} → (Natᴸ → Tree A) → Set
  Strict T = (k : Nat) → Asks (λ a → T (sucs k a))

  sides≡ : {A : Set} (T : Natᴸ → Tree A) (i : ID) {a b c d : Natᴸ} → a ≡ b → c ≡ d → choice i (T a) (T c) ≡ choice i (T b) (T d)
  sides≡ T i refl refl = refl

  module _ {A : Set} (T : Natᴸ → Tree A) (asks : Strict T) where

    after : (k : Nat) → Strict (λ a → T (sucs k a))
    after k j i l r = trans (cong T (sucs-sucs k j _)) (trans (asks (k + j) i l r)
      (sides≡ T i (sym (sucs-sucs k j l)) (sym (sucs-sucs k j r))))

    -- The supply of `+` goes down with the successors.
    in-sum : (s : Supply) (n : Natᴸ) → Strict (λ a → T ((s +ᴸ a) n))
    in-sum s n k i l r = go k s
      where
      down : Nat → Supply → Supply
      down zero    s = s
      down (suc k) s = down k (left (left s))
      out : (k : Nat) (s : Supply) (a : Natᴸ) → (s +ᴸ sucs k a) n ≡ sucs k ((down k s +ᴸ a) n)
      out zero    s a = refl
      out (suc k) s a = cong sucᴸ (out k (left (left s)) a)
      go : (k : Nat) (s : Supply) → T ((s +ᴸ sucs k (choiceᴺ i l r)) n) ≡ choice i (T ((s +ᴸ sucs k l) n)) (T ((s +ᴸ sucs k r) n))
      go k s = trans (cong T (out k s (choiceᴺ i l r))) (trans (asks k i _ _) (sides≡ T i (sym (out k s l)) (sym (out k s r))))

  -- A product with a successor is a sum, and asks where that asks.
  in-product : {A : Set} (T : Natᴸ → Tree A) → Strict T → (s : Supply) (n : Natᴸ) → Strict (λ a → T (×ᴸ s a n))
  in-product T asks s n zero    i l r = asks 0 i _ _
  in-product T asks s n (suc k) i l r = in-product (λ a → T ((left s +ᴸ a) n)) (in-sum T asks (left s) n) (left (left (right s))) n k i l r

  front-asks : {A : Set} (M : Price) (T : Natᴸ → Tree A) → Strict T → (e : Natᴸ) → Asks (λ a → T (front M e a))
  front-asks the-draw      T asks e = asks 0
  front-asks (add s M N)   T asks e = front-asks M (λ a → T ((s +ᴸ a) (lifted N e))) (in-sum T asks s (lifted N e)) e
  front-asks (times s M q) T asks e = front-asks M (λ a → T (×ᴸ s a (numᴸ q))) (in-product T asks s (numᴸ q)) e

  -- After the draw every use follows it, and the price is its value.
  priced : {A : Set} (e : Supply) (c : Nat) (M : Price) (T : Natᴸ → Tree A) → Strict T → (y f : Nat) (δ : Decisions) → Reaches e c y δ
         → search f δ (T (lifted M (upToᴸ e (numᴸ c)))) ≡ search f δ (T (numᴸ (value M y)))
  priced e c the-draw      T asks y f δ r = followed T (asks 0) c y e f δ r
  priced e c (add s M N)   T asks y f δ r =
    trans (priced e c M (λ a → T ((s +ᴸ a) E)) (in-sum T asks s E) y f δ r)
    (trans (cong (λ a → search f δ (T a)) (plus (value M y) s E))
    (trans (priced e c N (λ a → T (sucs (value M y) a)) (after T asks (value M y)) y f δ r)
    (cong (λ a → search f δ (T a)) (sucs-num (value M y) (value N y)))))
    where
    E = lifted N (upToᴸ e (numᴸ c))
  priced e c (times s M q) T asks y f δ r =
    trans (priced e c M (λ a → T (×ᴸ s a (numᴸ q))) (in-product T asks s (numᴸ q)) y f δ r)
    (cong (λ a → search f δ (T a)) (products (value M y) q s))

------------------------------------------------------------------------
-- 6. The programs: `x` from b at `d`, `y` from c at `e`, and the pair of the two draws. Each
-- has supplies of its own for the calls in the test. The two draws are at the same places.

module _ (d e : Supply) (t b c : Nat) where

  private
    X Y : Natᴸ
    X = upToᴸ d (numᴸ b)
    Y = upToᴸ e (numᴸ c)

  problem : (s₁ s₂ s₃ : Supply) → Price → Tree (Nat × Nat)
  problem s₁ s₂ s₃ M = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) ((s₃ +ᴸ X) (lifted M Y))) (pairᴸ X Y))

  private
    module _ (s₁ s₂ : Supply) where

      asked : Natᴸ → Tree (Nat × Nat)
      asked a = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) a) (pairᴸ X Y))

      asks : Strict asked
      asks k i l r = cong (λ z → observePair (settledᴸ s₁ z (pairᴸ X Y))) (through k s₂ (numᴸ t) i l r)

      -- A test after both draws
      test : (M : Price) (x y f : Nat) (δ : Decisions) → Reaches e c y δ
           → search f δ (asked (sucs x (front M Y (numᴸ y)))) ≡ only-if t (x + value M y) (search f δ (observePair (pairᴸ X Y)))
      test M x y f δ r =
        trans (sym (followed (λ a → asked (sucs x (front M Y a))) (front-asks M (λ a → asked (sucs x a)) (after asked asks x) Y) c y e f δ r))
        (trans (cong (λ a → search f δ (asked (sucs x a))) (together M Y))
        (trans (priced e c M (λ a → asked (sucs x a)) (after asked asks x) y f δ r)
        (trans (cong (λ a → search f δ (asked a)) (sucs-num x (value M y)))
        (trans (cong (λ z → search f δ (observePair (settledᴸ s₁ z (pairᴸ X Y)))) (subtracted t (x + value M y) s₂))
        (decides t (x + value M y) s₁ (pairᴸ X Y) f δ)))))

  -- For every fuel and after any decisions, also those that decide the two draws in part
  alike : (s₁ s₂ s₃ u₁ u₂ u₃ : Supply) (M N : Price) → ((y : Nat) → value M y ≡ value N y) → (f : Nat) (δ : Decisions)
        → search f δ (problem s₁ s₂ s₃ M) ≡ search f δ (problem u₁ u₂ u₃ N)
  alike s₁ s₂ s₃ u₁ u₂ u₃ M N same f δ =
    one-draw (λ a → asked s₁ s₂ ((s₃ +ᴸ a) (lifted M Y))) (λ a → asked u₁ u₂ ((u₃ +ᴸ a) (lifted N Y))) (λ _ _ _ → refl) (λ _ _ _ → refl) b d f δ λ x g ε _ _ →
    trans (open-up s₁ s₂ s₃ M x g ε)
    (trans (one-draw (λ a → asked s₁ s₂ (sucs x (front M Y a))) (λ a → asked u₁ u₂ (sucs x (front N Y a)))
      (front-asks M (λ a → asked s₁ s₂ (sucs x a)) (after (asked s₁ s₂) (asks s₁ s₂) x) Y)
      (front-asks N (λ a → asked u₁ u₂ (sucs x a)) (after (asked u₁ u₂) (asks u₁ u₂) x) Y) c e g ε λ y h ζ ry _ →
        trans (test s₁ s₂ M x y h ζ ry)
        (trans (cong (λ p → only-if t (x + p) (search h ζ (observePair (pairᴸ X Y)))) (same y)) (sym (test u₁ u₂ N x y h ζ ry))))
    (sym (open-up u₁ u₂ u₃ N x g ε)))
    where
    open-up : (s₁ s₂ s₃ : Supply) (M : Price) (x g : Nat) (ε : Decisions)
            → search g ε (asked s₁ s₂ ((s₃ +ᴸ numᴸ x) (lifted M Y))) ≡ search g ε (asked s₁ s₂ (sucs x (front M Y Y)))
    open-up s₁ s₂ s₃ M x g ε = cong (λ a → search g ε (asked s₁ s₂ a)) (trans (plus x s₃ (lifted M Y)) (cong (sucs x) (sym (together M Y))))
