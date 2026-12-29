{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: the search of CA19F's `bundle` after ANY decisions, at any supply. It draws x up to
-- b, then y up to x, then z up to c. So the bound of the second draw is the number that the
-- branch has drawn (the realised bound), and b (the initial bound) isn't in y's draw at all.
-- `Settled` says what a draw up to such a lifted number does.
module CA34A.Bundle where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import Kics.Examples
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA11H.Workload using (minusᴸ; lessᴸ; settledᴸ)
open import CA19F.Package using (tree)
open import CA19F.Queries using (bundleᴸ; bundle-offer)
open import CA33B.Draws using (Draw; rest; walk-rest; rest-kept)
open import CA34A.Settled

------------------------------------------------------------------------
-- 1. The test, as in CA33B.Search, which keeps these private

private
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

  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)


  counts : {A : Set} (k : Nat → Tree A) → Strict (λ a → observeNat a >>=ᵀ k)
  counts k j i l r = cong (_>>=ᵀ k) (go j)
    where
    go : (j : Nat) → observeNat (sucs j (choiceᴺ i l r)) ≡ choice i (observeNat (sucs j l)) (observeNat (sucs j r))
    go zero    = refl
    go (suc j) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (go j)

  known : {A : Set} (k : Nat → Tree A) (a : Natᴸ) (v f : Nat) (δ : Decisions) → Settles δ a v
        → search f δ (observeNat a >>=ᵀ k) ≡ search f δ (k v)
  known k a v f δ h = trans (seen (λ a → observeNat a >>=ᵀ k) (counts k) f δ 0 a v h) (cong (λ t → search f δ (t >>=ᵀ k)) (numeral v))

------------------------------------------------------------------------
-- 2. What the search returns, by loops: each draw from its rest, the second one from the rest of
-- a draw up to x. No name, tree or decision is in it.

weight : Nat → Nat → Nat → Nat
weight x y z = (x + suc (y + y)) + (z + (z + z))

loops : (t : Nat) (x-rest : Draw) (y-rest : Nat → Draw) (z-rest : Draw) (fuel : Nat) → Outcome (Nat × Nat)
loops t dx dy dz fuel = walk-rest fuel dx λ x f → walk-rest f (dy x) λ y f → walk-rest f dz λ z _ → only-if t (weight x y z) (single (x + y , z))

------------------------------------------------------------------------
-- 3. The program at the supply s, with the places of its calls

x-at y-at z-at : Supply → Supply
x-at s = left (left s)
y-at s = left (left (right s))
z-at s = left (left (right (right s)))

x-y : (s : Supply) (i : ID) → Below (x-at s) i → Below (y-at s) i → ⊥
x-y s = sides (false ∷ []) (false ∷ false ∷ []) s

x-z : (s : Supply) (i : ID) → Below (x-at s) i → Below (z-at s) i → ⊥
x-z s = sides (false ∷ []) (false ∷ false ∷ true ∷ []) s

y-z : (s : Supply) (i : ID) → Below (y-at s) i → Below (z-at s) i → ⊥
y-z s = sides (false ∷ []) (false ∷ false ∷ []) (right s)

private
  module Search (s : Supply) (b t c : Nat) (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ : Supply) where
    X Y Z twice-z : Natᴸ
    X = upToᴸ (x-at s) (numᴸ b)
    Y = upToᴸ (y-at s) X
    Z = upToᴸ (z-at s) (numᴸ c)
    twice-z = (s₇ +ᴸ Z) Z

    P : Pairᴸ
    P = pairᴸ ((s₈ +ᴸ X) Y) Z

    asked : Natᴸ → Tree (Nat × Nat)
    asked a = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) a) P)

    asks : Strict asked
    asks k i l r = cong (λ z → observePair (settledᴸ s₁ z P)) (through k s₂ (numᴸ t) i l r)

    -- The first part of the weight, and the uses of the three draws one after the other
    first : Natᴸ → Tree (Nat × Nat)
    first a = asked ((s₃ +ᴸ a) ((s₆ +ᴸ Z) twice-z))

    first-asks : Strict first
    first-asks = in-sum asked asks s₃ _

    of-x : Natᴸ → Tree (Nat × Nat)
    of-x a = first ((s₄ +ᴸ a) (sucᴸ ((s₅ +ᴸ Y) Y)))

    of-y : Nat → Natᴸ → Tree (Nat × Nat)
    of-y x a = first (sucs x (sucᴸ ((s₅ +ᴸ a) Y)))

    of-z : Nat → Natᴸ → Tree (Nat × Nat)
    of-z w a = asked (sucs w ((s₆ +ᴸ a) twice-z))

    of-x-asks : Strict of-x
    of-x-asks = in-sum first first-asks s₄ _

    of-y-asks : (x : Nat) → Strict (of-y x)
    of-y-asks x = in-sum (λ a → first (sucs x (sucᴸ a))) (after (λ a → first (sucs x a)) (after first first-asks x) 1) s₅ Y

    of-z-asks : (w : Nat) → Strict (of-z w)
    of-z-asks w = in-sum (λ a → asked (sucs w a)) (after asked asks w) s₆ twice-z

    -- After the three draws
    paid : (x y z f : Nat) (δ : Decisions) (a : Natᴸ) → Settles δ a z → Settles δ X x → Settles δ Y y → Settles δ Z z
         → search f δ (of-z (x + suc (y + y)) a) ≡ only-if t (weight x y z) (single (x + y , z))
    paid x y z f δ a h hx hy hz =
      trans (seen asked asks f δ 0 _ (weight x y z)
        (settled-sucs δ (x + suc (y + y)) _ _ (settled-sum δ s₆ a _ z (z + z) h (settled-sum δ s₇ Z Z z z hz hz))))
      (trans (cong (λ r → search f δ (observePair (settledᴸ s₁ r P))) (subtracted t (weight x y z) s₂))
      (trans (decides t (weight x y z) s₁ P f δ)
      (cong (only-if t (weight x y z)) (trans (known _ _ (x + y) f δ (settled-sum δ s₈ X Y x y hx hy)) (known _ Z z f δ hz)))))

    searched : (fuel : Nat) (δ : Decisions) → search fuel δ (of-x X) ≡ loops t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel
    searched fuel δ =
      drawn-below of-x (of-x-asks 0) _ (numᴸ b) b (x-at s) fuel δ (settled-num δ b) λ x f ε a ha hx kx _ →
      trans (seen of-x of-x-asks f ε 0 a x ha)
      (trans (cong (λ a → search f ε (first a)) (plus x s₄ _))
      (trans (drawn-below (of-y x) (of-y-asks x 0) (λ y f → walk-rest f (rest δ (z-at s) c) λ z _ → only-if t (weight x y z) (single (x + y , z)))
          X x (y-at s) f ε hx λ y g ζ a hy′ hy ky ey →
        trans (seen first first-asks g ζ 0 _ (x + suc (y + y)) (settled-sucs ζ x _ (suc (y + y)) (y + y , refl , settled-sum ζ s₅ a Y y y hy′ hy)))
        (trans (cong (λ a → search g ζ (asked a)) (plus (x + suc (y + y)) s₃ _))
        (trans (drawn-below (of-z (x + suc (y + y))) (of-z-asks (x + suc (y + y)) 0) (λ z _ → only-if t (weight x y z) (single (x + y , z)))
            (numᴸ c) c (z-at s) g ζ (settled-num ζ c) λ z j η a hz′ hz kz ez →
          paid x y z j η a hz′ (still ζ η ez X x (still ε ζ ey X x hx)) (still ζ η ez Y y hy) hz)
        (cong (λ r → walk-rest g r _) (rest-kept c (z-at s) δ ζ λ i q →
          trans (ky i λ p → y-z s i p q) (kx i λ p → x-z s i p q))))))
      (cong (λ r → walk-rest f r _) (rest-kept x (y-at s) δ ε λ i q → kx i λ p → x-y s i p q))))

------------------------------------------------------------------------
-- 4. The generated program. Agda compares the places of its calls.

tree-at : (s : Supply) (b t c : Nat) → Tree (Nat × Nat)
tree-at s b t c = observePair (bundleᴸ s (numᴸ b) (numᴸ t) (numᴸ c))

-- It's what the landed offer searches.
the-offer's : (s : Supply) (b t c : Nat) → tree bundle-offer s (((tt , numᴸ b) , numᴸ t) , numᴸ c) ≡ tree-at s b t c
the-offer's s b t c = refl

searched : (s : Supply) (b t c fuel : Nat) (δ : Decisions)
         → search fuel δ (tree-at s b t c) ≡ loops t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel
searched s b t c fuel δ = Search.searched s b t c (left r) (left (left (right r))) (left q) (left (left (right q))) (left (left n)) (left (left (right (right q)))) (left (left (right (right n)))) (left (left (left (right r)))) fuel δ
  where
  r q n : Supply
  r = right (right (right s))
  q = left (right (right (left (right r))))
  n = left (right (right (left (right q))))
