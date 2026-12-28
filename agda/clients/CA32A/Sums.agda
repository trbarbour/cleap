{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A: the search of `settled (minus t (x + M)) (pair x y)`, where `x` and `y` are drawn
-- once and `M` is ANY sum of uses of `y`. CA11H.Closed follows the search for the one sum
-- y + y. The guide's problems have longer ones, so here the sum is data, and one proof is for
-- all of them. Later uses of `y` follow the draw of the first one and cost no fuel.
module CA32A.Sums where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Examples
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; single; Asks; drawn; followed; Reaches; Open; Keeps; module Places)
open import CA11H.Workload using (minusᴸ; lessᴸ; settledᴸ)
open import CA11H.Closed using (only-if)

------------------------------------------------------------------------
-- 1. A sum of uses of one number. The supplies are those of the calls of `+`.

data Sum : Set where
  the-draw : Sum
  add      : Supply → Sum → Sum → Sum

value : Sum → Nat → Nat
value the-draw    y = y
value (add _ M N) y = value M y + value N y

lifted : Sum → Natᴸ → Natᴸ
lifted the-draw    a = a
lifted (add s M N) a = (s +ᴸ lifted M a) (lifted N a)

------------------------------------------------------------------------
-- 2. Arithmetic on lifted numbers. None of it depends on a supply.

private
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
-- 3. A sum in a place that asks for its number, below any successors

private
  Strict : {A : Set} → (Natᴸ → Tree A) → Set
  Strict T = (k : Nat) → Asks (λ a → T (sucs k a))

  module _ {A : Set} (T : Natᴸ → Tree A) (asks : Strict T) where

    sides≡ : (i : ID) {a b c d : Natᴸ} → a ≡ b → c ≡ d → choice i (T a) (T c) ≡ choice i (T b) (T d)
    sides≡ i refl refl = refl

    -- After successors, and as the first part of a sum, it still asks.
    after : (k : Nat) → Strict (λ a → T (sucs k a))
    after k j i l r = trans (cong T (sucs-sucs k j _)) (trans (asks (k + j) i l r)
      (sides≡ i (sym (sucs-sucs k j l)) (sym (sucs-sucs k j r))))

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
      go k s = trans (cong T (out k s (choiceᴺ i l r))) (trans (asks k i _ _) (sides≡ i (sym (out k s l)) (sym (out k s r))))

module _ {A : Set} (e : Supply) (c : Nat) where

  private
    E : Natᴸ
    E = upToᴸ e (numᴸ c)

  -- Every use follows a draw that is made.
  summed : (M : Sum) (T : Natᴸ → Tree A) → Strict T → (y f : Nat) (δ : Decisions) → Reaches e c y δ
         → search f δ (T (lifted M E)) ≡ search f δ (T (numᴸ (value M y)))
  summed the-draw    T asks y f δ r = followed T (asks 0) c y e f δ r
  summed (add s M N) T asks y f δ r =
    trans (summed M (λ a → T ((s +ᴸ a) (lifted N E))) (in-sum T asks s (lifted N E)) y f δ r)
    (trans (cong (λ a → search f δ (T a)) (plus (value M y) s (lifted N E)))
    (trans (summed N (λ a → T (sucs (value M y) a)) (after T asks (value M y)) y f δ r)
    (cong (λ a → search f δ (T a)) (sucs-num (value M y) (value N y)))))

  -- The first use makes the draw.
  first-use : (M : Sum) (T : Natᴸ → Tree A) → Strict T → (K : Nat → Nat → Outcome A) (f : Nat) (δ : Decisions) → Open e δ
            → ((y g : Nat) (ε : Decisions) → Reaches e c y ε → Keeps e δ ε → search g ε (T (numᴸ (value M y))) ≡ K y g)
            → search f δ (T (lifted M E)) ≡ walk f c K
  first-use the-draw    T asks K f δ o h = drawn T (asks 0) K c e f δ o h
  first-use (add s M N) T asks K f δ o h =
    first-use M (λ a → T ((s +ᴸ a) (lifted N E))) (in-sum T asks s (lifted N E)) K f δ o λ y g ε r k →
    trans (cong (λ a → search g ε (T a)) (plus (value M y) s (lifted N E)))
    (trans (summed N (λ a → T (sucs (value M y) a)) (after T asks (value M y)) y g ε r)
    (trans (cong (λ a → search g ε (T a)) (sucs-num (value M y) (value N y))) (h y g ε r k)))

------------------------------------------------------------------------
-- 4. The whole problem: `x` from b at `d`, `y` from c at `e`, and the pair of the two draws

private
  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

  known : {A : Set} (k : Nat → Tree A) (m v f : Nat) (s : Supply) (δ : Decisions) → Reaches s m v δ
        → search f δ (observeNat (upToᴸ s (numᴸ m)) >>=ᵀ k) ≡ search f δ (k v)
  known k m v f s δ r = trans (followed (λ a → observeNat a >>=ᵀ k) (λ _ _ _ → refl) m v s f δ r)
    (cong (λ t → search f δ (t >>=ᵀ k)) (numeral v))

module _ (s₁ s₂ s₃ d e : Supply) (apart : (i : ID) → Below d i → Below e i → ⊥) (M : Sum) (t b c : Nat) where

  private
    X Y : Natᴸ
    X = upToᴸ d (numᴸ b)
    Y = upToᴸ e (numᴸ c)

  problem : Tree (Nat × Nat)
  problem = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) ((s₃ +ᴸ X) (lifted M Y))) (pairᴸ X Y))

  private
    asked : Natᴸ → Tree (Nat × Nat)
    asked a = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) a) (pairᴸ X Y))

    asks : Strict asked
    asks k i l r = cong (λ z → observePair (settledᴸ s₁ z (pairᴸ X Y))) (through k s₂ (numᴸ t) i l r)

    open Places d e apart

  -- For every fuel, and after any decisions that aren't about the two draws
  followed-through : (f : Nat) (δ : Decisions) → Open d δ → Open e δ
                   → search f δ problem ≡ walk f b λ x g → walk g c λ y _ → only-if t (x + value M y) (single (x , y))
  followed-through f δ od oe =
    drawn (λ a → asked ((s₃ +ᴸ a) (lifted M Y))) (λ _ _ _ → refl) _ b d f δ od λ x g ε rx kx →
    trans (cong (λ a → search g ε (asked a)) (plus x s₃ (lifted M Y)))
    (first-use e c M (λ a → asked (sucs x a)) (after asked asks x) _ g ε (still-open δ ε oe kx) λ y j ζ ry ky →
    trans (cong (λ a → search j ζ (asked a)) (sucs-num x (value M y)))
    (trans (cong (λ z → search j ζ (observePair (settledᴸ s₁ z (pairᴸ X Y)))) (subtracted t (x + value M y) s₂))
    (trans (decides t (x + value M y) s₁ (pairᴸ X Y) j ζ)
    (cong (only-if t (x + value M y)) (trans (known _ b x j d ζ (still-reached b x ε ζ ky rx)) (known _ c y j e ζ ry))))))
