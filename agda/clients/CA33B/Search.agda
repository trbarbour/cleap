{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: the search of `settled (minus t (x + M)) (pair x y)` after ANY decisions, for every
-- price M of CA32B.Prices. That step compares two such programs and doesn't say what they
-- return. CA32A.Sums says it for open questions only. The arithmetic and the rules for uses of
-- `y` are CA32B's, which keeps them private.
module CA33B.Search where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Examples
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (single; Asks; followed; Reaches; Keeps; module Places)
open import CA11H.Closed using (only-if)
open import CA11H.Workload using (minusᴸ; lessᴸ; settledᴸ)
open import CA19F.Queries using (_×ⁿ_; ×ᴸ)
open import CA32B.Prices using (Price; the-draw; add; times; value; lifted; problem)
open import CA33B.Draws

------------------------------------------------------------------------
-- 1. As in CA32B.Prices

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
-- 2. The whole problem

  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

  known : {A : Set} (k : Nat → Tree A) (m v f : Nat) (s : Supply) (δ : Decisions) → Reaches s m v δ
        → search f δ (observeNat (upToᴸ s (numᴸ m)) >>=ᵀ k) ≡ search f δ (k v)
  known k m v f s δ r = trans (followed (λ a → observeNat a >>=ᵀ k) (λ _ _ _ → refl) m v s f δ r)
    (cong (λ t → search f δ (t >>=ᵀ k)) (numeral v))

-- What the search returns, from the rests of the two draws. No key, tree or decision is in it.
result-of : (price : Nat → Nat) (t : Nat) (x-rest y-rest : Draw) (fuel : Nat) → Outcome (Nat × Nat)
result-of price t dx dy fuel = walk-rest fuel dx λ x f → walk-rest f dy λ y _ → only-if t (x + price y) (single (x , y))

module _ (d e : Supply) (apart : (i : ID) → Below d i → Below e i → ⊥) (t b c : Nat) (s₁ s₂ s₃ : Supply) (M : Price) where

  private
    X Y : Natᴸ
    X = upToᴸ d (numᴸ b)
    Y = upToᴸ e (numᴸ c)

    asked : Natᴸ → Tree (Nat × Nat)
    asked a = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) a) (pairᴸ X Y))

    asks : Strict asked
    asks k i l r = cong (λ z → observePair (settledᴸ s₁ z (pairᴸ X Y))) (through k s₂ (numᴸ t) i l r)

    open Places d e apart

    -- The test after both draws, and the pair
    test : (x y f : Nat) (δ : Decisions) → Reaches d b x δ → Reaches e c y δ
         → search f δ (asked (sucs x (front M Y (numᴸ y)))) ≡ only-if t (x + value M y) (single (x , y))
    test x y f δ rx ry =
      trans (sym (followed (λ a → asked (sucs x (front M Y a))) (front-asks M (λ a → asked (sucs x a)) (after asked asks x) Y) c y e f δ ry))
      (trans (cong (λ a → search f δ (asked (sucs x a))) (together M Y))
      (trans (priced e c M (λ a → asked (sucs x a)) (after asked asks x) y f δ ry)
      (trans (cong (λ a → search f δ (asked a)) (sucs-num x (value M y)))
      (trans (cong (λ z → search f δ (observePair (settledᴸ s₁ z (pairᴸ X Y)))) (subtracted t (x + value M y) s₂))
      (trans (decides t (x + value M y) s₁ (pairᴸ X Y) f δ)
      (cong (only-if t (x + value M y)) (trans (known _ b x f d δ rx) (known _ c y f e δ ry))))))))

  searched : (fuel : Nat) (δ : Decisions) → search fuel δ (problem d e t b c s₁ s₂ s₃ M) ≡ result-of (value M) t (rest δ d b) (rest δ e c) fuel
  searched fuel δ =
    drawn-after (λ a → asked ((s₃ +ᴸ a) (lifted M Y))) (λ _ _ _ → refl) _ b d fuel δ λ x g ε rx kx →
    trans (cong (λ a → search g ε (asked a)) (trans (plus x s₃ (lifted M Y)) (cong (sucs x) (sym (together M Y)))))
    (trans (drawn-after (λ a → asked (sucs x (front M Y a))) (front-asks M (λ a → asked (sucs x a)) (after asked asks x) Y)
        (λ y _ → only-if t (x + value M y) (single (x , y))) c e g ε λ y j ζ ry ky → test x y j ζ (still-reached b x ε ζ ky rx) ry)
      (cong (λ r → walk-rest g r _) (rest-kept c e δ ε λ i below-e → kx i λ below-d → apart i below-d below-e)))
