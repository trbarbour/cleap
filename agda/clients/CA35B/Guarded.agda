{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: the search of `except` after ANY decisions, at any supply. It's the search of `bundle`
-- with one branch taken away. The part up to the test is CA34A.Bundle's, which keeps it private,
-- for any pair behind the test.
module CA35B.Guarded where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Examples
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ; observeNat)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA11H.Workload using (minusᴸ; lessᴸ; settledᴸ)
open import CA33B.Draws using (Draw; rest; walk-rest; rest-kept)
open import CA34A.Bundle using (weight; x-at; y-at; z-at; x-y; x-z; y-z)
open import CA34A.Settled
open import CA35B.Except

------------------------------------------------------------------------
-- 1. The loops over what is left of the three draws, with anything behind the test

branches : {A : Set} (t : Nat) (x-rest : Draw) (y-rest : Nat → Draw) (z-rest : Draw) (fuel : Nat) → (Nat → Nat → Nat → Outcome A) → Outcome A
branches t dx dy dz fuel K = walk-rest fuel dx λ x f → walk-rest f (dy x) λ y f → walk-rest f dz λ z _ → only-if t (weight x y z) (K x y z)

------------------------------------------------------------------------
-- 2. As in CA34A.Bundle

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

private
  module Search (s : Supply) (b t c : Nat) (s₁ s₂ s₃ s₄ s₅ s₆ s₇ : Supply)
    (P : Pairᴸ) (K : Nat → Nat → Nat → Outcome (Nat × Nat)) where
    X Y Z twice-z : Natᴸ
    X = upToᴸ (x-at s) (numᴸ b)
    Y = upToᴸ (y-at s) X
    Z = upToᴸ (z-at s) (numᴸ c)
    twice-z = (s₇ +ᴸ Z) Z

    -- What stands behind the test, once the three draws are settled
    Behind : Set
    Behind = (x y z f : Nat) (δ : Decisions) → Settles δ X x → Settles δ Y y → Settles δ Z z → search f δ (observePair P) ≡ K x y z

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
    paid : Behind → (x y z f : Nat) (δ : Decisions) (a : Natᴸ) → Settles δ a z → Settles δ X x → Settles δ Y y → Settles δ Z z
         → search f δ (of-z (x + suc (y + y)) a) ≡ only-if t (weight x y z) (K x y z)
    paid behind x y z f δ a h hx hy hz =
      trans (seen asked asks f δ 0 _ (weight x y z)
        (settled-sucs δ (x + suc (y + y)) _ _ (settled-sum δ s₆ a _ z (z + z) h (settled-sum δ s₇ Z Z z z hz hz))))
      (trans (cong (λ r → search f δ (observePair (settledᴸ s₁ r P))) (subtracted t (weight x y z) s₂))
      (trans (decides t (weight x y z) s₁ P f δ)
      (cong (only-if t (weight x y z)) (behind x y z f δ hx hy hz))))

    searched : Behind → (fuel : Nat) (δ : Decisions) → search fuel δ (of-x X) ≡ branches t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel K
    searched behind fuel δ =
      drawn-below of-x (of-x-asks 0) _ (numᴸ b) b (x-at s) fuel δ (settled-num δ b) λ x f ε a ha hx kx _ →
      trans (seen of-x of-x-asks f ε 0 a x ha)
      (trans (cong (λ a → search f ε (first a)) (plus x s₄ _))
      (trans (drawn-below (of-y x) (of-y-asks x 0) (λ y f → walk-rest f (rest δ (z-at s) c) λ z _ → only-if t (weight x y z) (K x y z))
          X x (y-at s) f ε hx λ y g ζ a hy′ hy ky ey →
        trans (seen first first-asks g ζ 0 _ (x + suc (y + y)) (settled-sucs ζ x _ (suc (y + y)) (y + y , refl , settled-sum ζ s₅ a Y y y hy′ hy)))
        (trans (cong (λ a → search g ζ (asked a)) (plus (x + suc (y + y)) s₃ _))
        (trans (drawn-below (of-z (x + suc (y + y))) (of-z-asks (x + suc (y + y)) 0) (λ z _ → only-if t (weight x y z) (K x y z))
            (numᴸ c) c (z-at s) g ζ (settled-num ζ c) λ z j η a hz′ hz kz ez →
          paid behind x y z j η a hz′ (still ζ η ez X x (still ε ζ ey X x hx)) (still ζ η ez Y y hy) hz)
        (cong (λ r → walk-rest g r _) (rest-kept c (z-at s) δ ζ λ i q →
          trans (ky i λ p → y-z s i p q) (kx i λ p → x-z s i p q))))))
      (cong (λ r → walk-rest f r _) (rest-kept x (y-at s) δ ε λ i q → kx i λ p → x-y s i p q))))

------------------------------------------------------------------------
-- 3. The guard. It asks no question of its own: x and y are settled when the test is passed.

private
  settled-down : (δ : Decisions) (s : Supply) (a : Natᴸ) (n : Nat) → Settles δ a n → Settles δ (one-downᴸ s a) (one-down n)
  settled-down δ s zeroᴸ           n e             = cong one-down e
  settled-down δ s (sucᴸ a)        n (w , refl , h) = h
  settled-down δ s (choiceᴺ i l r) n (inl (d , h)) = inl (d , settled-down δ s l n h)
  settled-down δ s (choiceᴺ i l r) n (inr (d , h)) = inr (d , settled-down δ s r n h)

  settled-less : (δ : Decisions) (s : Supply) (a b : Natᴸ) (m n : Nat) → Settles δ a m → Settles δ b n → Settles δ (less-byᴸ s a b) (less-by m n)
  settled-less δ s a zeroᴸ           m n h refl             = h
  settled-less δ s a (sucᴸ b)        m n h (w , refl , k)   = settled-down δ (left s) _ (less-by m w) (settled-less δ (left (left (right s))) a b m w h k)
  settled-less δ s a (choiceᴺ i l r) m n h (inl (d , k)) = inl (d , settled-less δ s a l m n h k)
  settled-less δ s a (choiceᴺ i l r) m n h (inr (d , k)) = inr (d , settled-less δ s a r m n h k)

  settled-apart : (δ : Decisions) (s : Supply) (a b : Natᴸ) (m n : Nat) → Settles δ a m → Settles δ b n → Settles δ (apartᴸ s a b) (apart m n)
  settled-apart δ s a b m n h k = settled-sum δ (left s) _ _ _ _ (settled-less δ (left (left (right s))) a b m n h k) (settled-less δ (left (left (right (right s)))) b a n m k h)

if-apart : {A : Set} → Nat → Outcome A → Outcome A
if-apart zero    o = outcome [] exhausted
if-apart (suc _) o = o

private
  guarded : (s : Supply) (p : Pairᴸ) (f : Nat) (δ : Decisions) (a : Natᴸ) (n : Nat) → Settles δ a n
          → search f δ (observePair (unless-zeroᴸ s a p)) ≡ if-apart n (search f δ (observePair p))
  guarded s p f δ zeroᴸ           n refl          = refl
  guarded s p f δ (sucᴸ a)        n (w , refl , h) = refl
  guarded s p f δ (choiceᴺ i l r) n (inl (d , h)) = trans (cong (λ c → searchC c f δ i (observePair (unless-zeroᴸ s l p)) (observePair (unless-zeroᴸ s r p))) d) (guarded s p f δ l n h)
  guarded s p f δ (choiceᴺ i l r) n (inr (d , h)) = trans (cong (λ c → searchC c f δ i (observePair (unless-zeroᴸ s l p)) (observePair (unless-zeroᴸ s r p))) d) (guarded s p f δ r n h)

------------------------------------------------------------------------
-- 4. The generated program. Agda compares the places of its calls.

except-at : (s : Supply) (b t c u v : Nat) → Tree (Nat × Nat)
except-at s b t c u v = observePair (exceptᴸ s (numᴸ b) (numᴸ t) (numᴸ c) (numᴸ u) (numᴸ v))

searched : (s : Supply) (b t c u v fuel : Nat) (δ : Decisions)
         → search fuel δ (except-at s b t c u v)
         ≡ branches t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel λ x y z → if-apart (apart x u + apart y v) (single (x + y , z))
searched s b t c u v fuel δ = Search.searched s b t c (left r) (left (left (right r))) (left q) (left (left (right q))) (left (left n)) (left (left (right (right q)))) (left (left (right (right n))))
    (unless-zeroᴸ g ((h +ᴸ apartᴸ a₁ X (numᴸ u)) (apartᴸ a₂ Y (numᴸ v))) (pairᴸ ((p +ᴸ X) Y) Z)) _ behind fuel δ
  where
  r q n g h a₁ a₂ p : Supply
  r = right (right (right s))
  q = left (right (right (left (right r))))
  n = left (right (right (left (right q))))
  g = left (left (right (right r)))
  h = left (left (right (left (right (right r)))))
  a₁ = left (left (right (left (right (left (right (right r)))))))
  a₂ = left (left (right (right (left (right (left (right (right r))))))))
  p = left (left (left (right (right (left (right (right r)))))))
  X = upToᴸ (x-at s) (numᴸ b)
  Y = upToᴸ (y-at s) X
  Z = upToᴸ (z-at s) (numᴸ c)
  behind : _
  behind x y z f δ hx hy hz = trans
    (guarded g _ f δ _ _ (settled-sum δ h _ _ _ _ (settled-apart δ a₁ X _ x u hx (settled-num δ u)) (settled-apart δ a₂ Y _ y v hy (settled-num δ v))))
    (cong (if-apart (apart x u + apart y v)) (trans (known _ _ (x + y) f δ (settled-sum δ p X Y x y hx hy)) (known _ Z z f δ hz)))
