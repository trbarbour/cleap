{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: the three private lemmas that CA37B takes from CA35B.Run, proved again from public ones, with the same types. So CA37B needs no private
-- name, and no new statement either. The proofs are the landed ones.
module CA38P.Reply where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import Kics.Runtime hiding (exact; run)
open import CA10F.Closed using (next)
open import CA10F.Exact using (≤-trans)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (when)
open import CA33B.Draws using (rest; restC; walk-rest)
open import CA34A.Asked using (names-at)
open import CA34A.Bundle using (weight; x-at; y-at; z-at)
open import CA35B.Depths
open import CA35B.Guarded using (branches; if-apart)
open import CA35B.Language
open import CA35B.Rows
open import CA35B.Run using (nums-x; nums-y; nums-z)

private variable
  A : Set

-- Names for the condition M, and a test behind them for the rest of H
tested-rows : (s : Supply) (H M g : Condition) (b t c fuel : Nat) (n : Named M b)
            → ((x y : Nat) → (M x y && g x y) ≡ H x y)
            → (K : Nat → Nat → Nat → Outcome (Nat × Nat)) → ((x y z : Nat) → Of (when (g x y) ((x + y , z) ∷ [])) (K x y z))
            → Of (wanted H b t c) (branches t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K)
tested-rows s H M g b t c fuel n split-up K h = subst (λ xs → Of xs (branches t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K)) same (rows-of t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K (λ x y z → when (g x y) ((x + y , z) ∷ [])) h)
  where
  e = names-at s b c (list n)
  p : Nat → Bool
  p x = keeps (about-x (list n) b) b (b - x)
  q : Nat → Nat → Bool
  q x y = keeps (about-y (list n)) x (x - y)
  row : Nat → Nat → Nat → List (Nat × Nat)
  row x y z = when (t == weight x y z) (when (g x y) ((x + y , z) ∷ []))
  same : (each (nums (rest e (x-at s) b)) λ x → each (nums (rest e (y-at s) x)) λ y → each (nums (rest e (z-at s) c)) (row x y)) ≡ wanted H b t c
  same = trans (cong (λ xs → each xs λ x → each (nums (rest e (y-at s) x)) λ y → each (nums (rest e (z-at s) c)) (row x y)) (nums-x s (list n) b c))
    (trans (each≡ (sift p (down b)) λ x → trans (cong (λ xs → each xs λ y → each (nums (rest e (z-at s) c)) (row x y)) (nums-y s (list n) b c x))
      (each≡ (sift (q x) (down x)) λ y → cong (λ xs → each xs (row x y)) (nums-z s (list n) b c (quiet n))))
    (from-parts p q H g b t c
      λ x y x≤ y≤ → trans (cong (_&& g x y) (exact n x y x≤ y≤)) (split-up x y)))

------------------------------------------------------------------------
-- Fuel that ends the loops

private
  sum-up : (a b f : Nat) → (a + b) ≤ f → b ≤ f
  sum-up zero    b f       h = h
  sum-up (suc a) b zero    h = ⊥-elim h
  sum-up (suc a) b (suc f) h = ≤-up b f (sum-up a b f h)

  less-sum : (x b n : Nat) → x ≤ b → (x + n) ≤ (b + n)
  less-sum zero    zero    n h = ≤-self n
  less-sum zero    (suc b) n h = ≤-up n (b + n) (less-sum zero b n tt)
  less-sum (suc x) zero    n h = ⊥-elim h
  less-sum (suc x) (suc b) n h = less-sum x b n h

  joined-ended : (o u : Outcome A) → Exhausted (status o) → Exhausted (status u) → Exhausted (status (join o u))
  joined-ended (outcome _ exhausted) (outcome _ exhausted) _ _ = tt
  joined-ended (outcome _ exhausted) (outcome _ cut)       _ e = e
  joined-ended (outcome _ cut)       u                     e _ = e

  walk-ended : (δ : Decisions) (m n f : Nat) (s : Supply) (K : Nat → Nat → Outcome A) → (m + n) ≤ f
             → ((v g : Nat) → v ≤ m → n ≤ g → Exhausted (status (K v g))) → Exhausted (status (walk-rest f (rest δ s m) K))
  walk-ended δ zero    n f       s K h k = k 0 f tt h
  walk-ended δ (suc m) n zero    s K h k = ⊥-elim h
  walk-ended δ (suc m) n (suc f) s K h k = by (decided s δ)
    where
    deeper : (f : Nat) → (m + n) ≤ f → Exhausted (status (walk-rest f (rest δ (next s) m) K))
    deeper f h = walk-ended δ m n f (next s) K h λ v g v≤ n≤ → k v g (≤-up v m v≤) n≤
    by : (d : Maybe Bool) → Exhausted (status (walk-rest (suc f) (restC d δ s m) K))
    by (just false) = k (suc m) (suc f) (≤-self m) (≤-up n f (sum-up m n f h))
    by (just true)  = deeper (suc f) (≤-up (m + n) f h)
    by nothing      = joined-ended (K (suc m) f) (walk-rest f (rest δ (next s) m) K) (k (suc m) f (≤-self m) (sum-up m n f h)) (deeper f h)

  paid-ended : (t k : Nat) (o : Outcome A) → Exhausted (status o) → Exhausted (status (only-if t k o))
  paid-ended zero    zero    o e = e
  paid-ended zero    (suc k) o e = tt
  paid-ended (suc t) zero    o e = tt
  paid-ended (suc t) (suc k) o e = paid-ended t k o e

branches-ended : (δ : Decisions) (s₁ s₂ s₃ : Supply) (b t c fuel : Nat) (K : Nat → Nat → Nat → Outcome A) → ((x y z : Nat) → Exhausted (status (K x y z)))
               → (b + (b + (c + 0))) ≤ fuel → Exhausted (status (branches t (rest δ s₁ b) (rest δ s₂) (rest δ s₃ c) fuel K))
branches-ended δ s₁ s₂ s₃ b t c fuel K e h = walk-ended δ b (b + (c + 0)) fuel s₁ _ h λ x f x≤ f≤ →
  walk-ended δ x (c + 0) f s₂ _ (≤-trans (x + (c + 0)) (b + (c + 0)) f (less-sum x b (c + 0) x≤) f≤) λ y g _ g≤ →
  walk-ended δ c 0 g s₃ _ g≤ λ z _ _ _ → paid-ended t (weight x y z) _ (e x y z)

if-apart-ended : (n : Nat) (o : Outcome A) → Exhausted (status o) → Exhausted (status (if-apart n o))
if-apart-ended zero    o e = tt
if-apart-ended (suc n) o e = e
