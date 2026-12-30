{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C: three draws in a chain. x goes up to b, y up to x and z up to y. So the bound of the third
-- draw depends on the second, and that one's on the first. The places, the bounds and the separation
-- of the draws come from the evidence that `derive` makes. No path is written here.
module CA35C.Chain where

open import Kics.Base
open import Kics.Source
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Examples
open import Kics.Types using (Natᴸ; failᴺ; choiceᴺ; observeNat)
open import Kics.Supplies using (Below)
open import Link.Certify using (certify)
open import Link.Derive using (derive)
open import Link.Places using (TranslatesFor)
open import Link.Read using (Envᴸ)
open import Link.Translate using (Apart; below)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import Translated using (upToᵗ; +ᵗ)
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA11H.Linked using (minusᵗ; settledᵗ)
open import CA11H.Workload using (minus; settled; minusᴸ; lessᴸ; settledᴸ; minusᴱ; settledᴱ)
open import CA19F.Queries using (R-bundle)
open import CA33B.Draws using (Draw; rest; walk-rest; rest-kept)
open import CA34A.Settled
open import CA34B.Sites

------------------------------------------------------------------------
-- 1. The program and its evidence

chain : Nat → Nat → Pair
chain b t = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn (bind z ⇐ upTo y inn settled (minus t ((x + y) + z)) (pair x y)))

unquoteDecl chainᴸ chainᴱ R-chain = certify R-bundle (quote chain) chainᴸ chainᴱ R-chain

chainᵗ : TranslatesFor R-chain chain
chainᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-chain chain

numbers : (b t : Nat) → Envᴸ (∅ ▸ nat ▸ nat)
numbers b t = (tt , numᴸ b) , numᴸ t

tree-at : (s : Supply) (b t : Nat) → Tree (Nat × Nat)
tree-at s b t = observePair (chainᴸ s (numᴸ b) (numᴸ t))

------------------------------------------------------------------------
-- 2. The three draws, as the evidence describes them

all-covered : (s : Supply) → Covered (chainᵗ s)
all-covered s = _

module _ (s : Supply) (b t : Nat) where

  -- Agda finds the three sites from the list.
  three-draws : Σ Site λ σ → Σ Site λ τ → Σ Site λ υ → sites (chainᵗ s) (numbers b t) ≡ σ ∷ τ ∷ υ ∷ []
  three-draws = _ , _ , _ , refl

  site-x site-y site-z : Site
  site-x = fst three-draws
  site-y = fst (snd three-draws)
  site-z = fst (snd (snd three-draws))

  -- The chain: each bound is the draw before.
  bounds : (bound site-x ≡ numᴸ b) × (bound site-y ≡ upToᴸ (place site-x) (bound site-x)) × (bound site-z ≡ upToᴸ (place site-y) (bound site-y))
  bounds = refl , refl , refl

  regions : (region site-x ≡ below (place site-x)) × (region site-y ≡ below (place site-y)) × (region site-z ≡ below (place site-z))
  regions = refl , refl , refl

  separated : Separate (site-x ∷ site-y ∷ site-z ∷ [])
  separated = separate (chainᵗ s) (numbers b t)

  x-y : Apart (region site-x) (region site-y)
  x-y = fst (fst separated)
  x-z : Apart (region site-x) (region site-z)
  x-z = fst (snd (fst separated))
  y-z : Apart (region site-y) (region site-z)
  y-z = fst (fst (snd separated))

------------------------------------------------------------------------
-- 3. What the search returns, by loops

loops : (t : Nat) (x-rest : Draw) (y-rest z-rest : Nat → Draw) (fuel : Nat) → Outcome (Nat × Nat)
loops t dx dy dz fuel = walk-rest fuel dx λ x f → walk-rest f (dy x) λ y f → walk-rest f (dz y) λ z _ → only-if t ((x + y) + z) (single (x , y))

------------------------------------------------------------------------
-- 4. The test. This part is as in CA34A.Bundle, which keeps it private.

private
  through : (k : Nat) (s : Supply) (m : Natᴸ) (i : ID) (l r : Natᴸ)
          → minusᴸ s m (sucs k (choiceᴺ i l r)) ≡ choiceᴺ i (minusᴸ s m (sucs k l)) (minusᴸ s m (sucs k r))
  through zero    s m i l r = refl
  through (suc k) s m i l r = cong (lessᴸ (left s)) (through k (left (left (right s))) m i l r)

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
-- 5. The search. Only the order in which this program's test asks is written by hand: x, then y, then z.

-- Three places that share no name are all that it needs.
private
  module Search (at-x at-y at-z : Supply)
    (x-y : Apart (below at-x) (below at-y)) (x-z : Apart (below at-x) (below at-z)) (y-z : Apart (below at-y) (below at-z))
    (b t : Nat) (s₁ s₂ s₃ s₄ : Supply) where
    X Y Z : Natᴸ
    X = upToᴸ at-x (numᴸ b)
    Y = upToᴸ at-y X
    Z = upToᴸ at-z Y

    asked first of-x : Natᴸ → Tree (Nat × Nat)
    asked a = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) a) (pairᴸ X Y))
    first a = asked ((s₃ +ᴸ a) Z)
    of-x a  = first ((s₄ +ᴸ a) Y)

    asks : Strict asked
    asks k i l r = cong (λ z → observePair (settledᴸ s₁ z (pairᴸ X Y))) (through k s₂ (numᴸ t) i l r)

    first-asks : Strict first
    first-asks = in-sum asked asks s₃ Z

    -- After the three draws
    paid : (x y z f : Nat) (δ : Decisions) (a : Natᴸ) → Settles δ a z → Settles δ X x → Settles δ Y y
         → search f δ (asked (sucs (x + y) a)) ≡ only-if t ((x + y) + z) (single (x , y))
    paid x y z f δ a h hx hy =
      trans (seen asked asks f δ 0 _ ((x + y) + z) (settled-sucs δ (x + y) a z h))
      (trans (cong (λ r → search f δ (observePair (settledᴸ s₁ r (pairᴸ X Y)))) (subtracted t ((x + y) + z) s₂))
      (trans (decides t ((x + y) + z) s₁ (pairᴸ X Y) f δ)
      (cong (only-if t ((x + y) + z)) (trans (known _ X x f δ hx) (known _ Y y f δ hy)))))

    searched : (fuel : Nat) (δ : Decisions) → search fuel δ (of-x X) ≡ loops t (rest δ at-x b) (rest δ at-y) (rest δ at-z) fuel
    searched fuel δ =
      drawn-below of-x (in-sum first first-asks s₄ Y 0) _ (numᴸ b) b at-x fuel δ (settled-num δ b) λ x f ε a ha hx kx _ →
      trans (seen of-x (in-sum first first-asks s₄ Y) f ε 0 a x ha)
      (trans (cong (λ a → search f ε (first a)) (plus x s₄ Y))
      (trans (drawn-below (λ a → first (sucs x a)) (after first first-asks x 0) (λ y f → walk-rest f (rest δ at-z y) λ z _ → only-if t ((x + y) + z) (single (x , y)))
          X x at-y f ε hx λ y g ζ a hy′ hy ky ey →
        trans (seen first first-asks g ζ 0 _ (x + y) (settled-sucs ζ x a y hy′))
        (trans (cong (λ a → search g ζ (asked a)) (plus (x + y) s₃ Z))
        (trans (drawn-below (λ a → asked (sucs (x + y) a)) (after asked asks (x + y) 0) (λ z _ → only-if t ((x + y) + z) (single (x , y)))
            Y y at-z g ζ hy λ z j η a hz′ hz kz ez →
          paid x y z j η a hz′ (still ζ η ez X x (still ε ζ ey X x hx)) (still ζ η ez Y y hy))
        (cong (λ r → walk-rest g r _) (rest-kept y at-z δ ζ λ i q →
          trans (ky i λ p → y-z i p q) (kx i λ p → x-z i p q))))))
      (cong (λ r → walk-rest f r _) (rest-kept x at-y δ ε λ i q → kx i λ p → x-y i p q))))

-- The generated program, at the places that the evidence gives. The supplies of the test and of the
-- sums don't matter.
searched : (s : Supply) (b t fuel : Nat) (δ : Decisions)
         → search fuel δ (tree-at s b t) ≡ loops t (rest δ (place (site-x s b t)) b) (rest δ (place (site-y s b t))) (rest δ (place (site-z s b t))) fuel
searched s b t fuel δ = Search.searched (place (site-x s b t)) (place (site-y s b t)) (place (site-z s b t)) (x-y s b t) (x-z s b t) (y-z s b t) b t s s s s fuel δ
