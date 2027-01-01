{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, for blocks on bits. A block has 2^k tuples or none. So another member shares all of the anchor or at most half of it. If the exact
-- numbers give a positive excess, all further members but one share the whole anchor. The excess is then what the last one shares, and that is
-- the number of tuples in all five: `exact-if-positive`. In general it is a lower bound only (`CA38F.Strict`).
module CA38F.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-comm ; +-zero ; reflexive)
open import CA13H.Language using (Val)
open import CA15C.Finite using (val-discrete)
open import CA24K.Classes using (free-classes)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; block ; joint ; tuples ; power-of)
open import CA31F.Right using (module Kept)
open import CA35D.Right using (All-in)
open import CA37F.Anchor using (all-but-one)
import CA37F.Right as Anchored
import CA38F.Right as Right

private variable
  j : Nat

private
  -- All of p, or at most half
  All-or-half : Nat → Nat → Set
  All-or-half p v = (v ≡ p) ⊎ (v + v ≤ p)

  double : Nat → Nat
  double a = a + a

  doubled : (a : Nat) → double a ≡ a + a
  doubled a = refl

  halves : (a b : Nat) → a + a ≤ b + b → a ≤ b
  halves zero    b       h = tt
  halves (suc a) zero    ()
  halves (suc a) (suc b) h = halves a b (subst₂ (next a a) (next b b) h)
    where
    next : (a b : Nat) → a + suc b ≡ suc (a + b)
    next zero    b = refl
    next (suc a) b = cong suc (next a b)
    subst₂ : {x x′ y y′ : Nat} → x ≡ suc x′ → y ≡ suc y′ → x ≤ y → x′ ≤ y′
    subst₂ refl refl h = h

  positive : (a : Nat) → power-of a + power-of a ≤ 1 → ⊥
  positive zero    ()
  positive (suc a) h = positive a (≤-trans (power-of a + power-of a) (power-of (suc a)) 1 (reflexive (sym (doubled (power-of a)))) (≤-trans (power-of (suc a)) (power-of (suc a) + power-of (suc a)) 1 (first-part (power-of (suc a)) _) h))
    where
    first-part : (a b : Nat) → a ≤ a + b
    first-part zero    b = tt
    first-part (suc a) b = first-part a b

  powers : (a b : Nat) → power-of a ≤ power-of b → All-or-half (power-of b) (power-of a)
  powers zero    zero    _ = inl refl
  powers zero    (suc b) _ = inr (two b)
    where
    two : (b : Nat) → 2 ≤ power-of (suc b)
    two zero    = tt
    two (suc b) = subst (2 ≤_) (sym (doubled (power-of (suc b)))) (≤-trans 2 (power-of (suc b)) (power-of (suc b) + power-of (suc b)) (two b) (first-part (power-of (suc b)) _))
      where
      first-part : (a b : Nat) → a ≤ a + b
      first-part zero    b = tt
      first-part (suc a) b = first-part a b
  powers (suc a) zero    h = ⊥-elim (positive a (subst (_≤ 1) (doubled (power-of a)) h))
  powers (suc a) (suc b) h = by (powers a b (halves (power-of a) (power-of b) (subst (_≤ power-of b + power-of b) (doubled (power-of a)) (subst (power-of (suc a) ≤_) (doubled (power-of b)) h))))
    where
    by : All-or-half (power-of b) (power-of a) → All-or-half (power-of (suc b)) (power-of (suc a))
    by (inl e) = inl (cong double e)
    by (inr l) = inr (subst (power-of (suc a) + power-of (suc a) ≤_) (sym (doubled (power-of b)))
      (+-mono (power-of (suc a)) (power-of b) (power-of (suc a)) (power-of b) (subst (_≤ power-of b) (sym (doubled (power-of a))) l) (subst (_≤ power-of b) (sym (doubled (power-of a))) l)))

  Power : Nat → Set
  Power v = (v ≡ 0) ⊎ Σ Nat λ c → v ≡ power-of c

  tuples-power : (b : Block j) → Power (tuples b)
  tuples-power {j} (block w s ds) = by (free-classes w j s ds)
    where
    open import CA27F.Union using (power-or-none)
    by : (m : Maybe Nat) → Power (power-or-none m)
    by nothing  = inl refl
    by (just c) = inr (c , refl)

  all-or-half : (p v : Nat) → Power p → Power v → v ≤ p → All-or-half p v
  all-or-half p v P             (inl e)       h = inr (subst (λ v → v + v ≤ p) (sym e) tt)
  all-or-half p v (inl e)       (inr (c , f)) h = inl (trans (only-zero v (subst (v ≤_) e h)) (sym e))
    where
    only-zero : (v : Nat) → v ≤ 0 → v ≡ 0
    only-zero zero    _ = refl
    only-zero (suc v) ()
  all-or-half p v (inr (a , e)) (inr (c , f)) h =
    subst (λ p → All-or-half p v) (sym e) (subst (All-or-half (power-of a)) (sym f) (powers c a (subst (_≤ power-of a) f (subst (v ≤_) e h))))

module Of (j : Nat) where
  open Anchored.Of j using (with-all ; all-met)
  open Right.General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right using (lower-bound)
  open Kept (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right using (fewer)

  private
    module _ (p : Block j) where
      P = tuples p

      each-one : (b : Block j) → tuples (joint p b) ≤ P
      each-one b = fewer (joint p b) p λ v s → fst (fst (joint-exact p b v) s)

      whole-or-half : (b : Block j) → All-or-half P (tuples (joint p b))
      whole-or-half b = all-or-half P (tuples (joint p b)) (tuples-power p) (tuples-power (joint p b)) (each-one b)

      -- Too little together, or exactly one counts
      One-counts : List (Block j) → Set
      One-counts bs = Σ (Block j) λ b → (b ∈ bs) × (all-met p bs ≡ all-but-one P bs + tuples (joint p b))

      together : (b : Block j) (bs : List (Block j)) → (all-met p (b ∷ bs) ≤ all-but-one P (b ∷ bs)) ⊎ One-counts (b ∷ bs)
      together b []       = inr (b , inl refl , +-zero (tuples (joint p b)))
      together b (c ∷ bs) = by (together c bs) (whole-or-half b)
        where
        M = tuples (joint p b)
        S = all-met p (c ∷ bs)
        T = all-but-one P (c ∷ bs)
        by : _ → All-or-half P M → (M + S ≤ P + T) ⊎ One-counts (b ∷ c ∷ bs)
        by (inl l)           _ = inl (+-mono M P S T (each-one b) l)
        by (inr (u , m , e)) h = on h (whole-or-half u)
          where
          U = tuples (joint p u)
          on : All-or-half P M → All-or-half P U → (M + S ≤ P + T) ⊎ One-counts (b ∷ c ∷ bs)
          on (inl q) _       = inr (u , inr m , trans (cong (_+ S) q) (trans (cong (P +_) e) (arrange (P ∷ T ∷ U ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) ((# 0 ⊕ # 1) ⊕ # 2) refl)))
          on (inr _) (inl q) = inr (b , inl refl , trans (cong (M +_) (trans e (cong (T +_) q))) (arrange (M ∷ T ∷ P ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) ((# 2 ⊕ # 1) ⊕ # 0) refl))
          on (inr k) (inr l) = inl (subst (_≤ P + T) (trans (arrange (M ∷ U ∷ T ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl) (cong (M +_) (sym e)))
            (+-mono (M + U) P T T (halves (M + U) P (subst (_≤ P + P) (arrange (M ∷ U ∷ []) ((# 0 ⊕ # 0) ⊕ (# 1 ⊕ # 1)) ((# 0 ⊕ # 1) ⊕ (# 0 ⊕ # 1)) refl) (+-mono (M + M) P (U + U) P k l))) (≤-refl T)))

      in-each : (bs : List (Block j)) (v : Val j) → Shows (with-all p bs) v → Shows p v × ((b : Block j) → b ∈ bs → Shows (joint p b) v)
      in-each []       v s = s , λ _ ()
      in-each (b ∷ bs) v s = let y , z = fst (joint-exact (with-all p bs) b v) s ; w , f = in-each bs v y in
        w , λ { c (inl e) → subst (λ b → Shows (joint p b) v) e (snd (joint-exact p b v) (w , z)) ; c (inr m) → f c m }

    none-left : (a b : Nat) → a ≤ b → a - b ≡ 0
    none-left zero    zero    _ = refl
    none-left zero    (suc b) _ = refl
    none-left (suc a) zero    ()
    none-left (suc a) (suc b) h = none-left a b h

    what-is-left : (a b : Nat) → (a + b) - a ≡ b
    what-is-left zero    b = refl
    what-is-left (suc a) b = what-is-left a b

    meets : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    meets zero    zero    _ _ = refl
    meets zero    (suc b) _ ()
    meets (suc a) zero    ()
    meets (suc a) (suc b) h k = cong suc (meets a b h k)

  exact-if-positive : (p : Block j) (bs : List (Block j)) (k : Nat) → all-met p bs - all-but-one (tuples p) bs ≡ suc k → tuples (with-all p bs) ≡ suc k
  exact-if-positive p []       k ()
  exact-if-positive p (b ∷ bs) k e = by (together p b bs)
    where
    W = with-all p (b ∷ bs)
    by : _ → tuples W ≡ suc k
    by (inl l)           = ⊥-elim (never (trans (sym (none-left (all-met p (b ∷ bs)) (all-but-one (tuples p) (b ∷ bs)) l)) e))
      where
      never : 0 ≡ suc k → ⊥
      never ()
    by (inr (c , m , q)) = trans (meets (tuples W) (tuples (joint p c)) (fewer W (joint p c) λ v s → snd (in-each p (b ∷ bs) v s) c m) (subst (_≤ tuples W) left (lower-bound p (b ∷ bs)))) (trans (sym left) e)
      where
      left : all-met p (b ∷ bs) - all-but-one (tuples p) (b ∷ bs) ≡ tuples (joint p c)
      left = trans (cong (_- all-but-one (tuples p) (b ∷ bs)) q) (what-is-left (all-but-one (tuples p) (b ∷ bs)) (tuples (joint p c)))
