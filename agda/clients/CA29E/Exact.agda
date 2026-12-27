{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29E, the theorems: all seven numbers are CA28P's, for any three blocks. So the number
-- of the union is, too.
module CA29E.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Exact using (triple-exact ; Any ; any-right)
open import CA28P.Three
open import CA29E.Short

private variable
  j : Nat

------------------------------------------------------------------------
-- 1. A number is zero just when the block shows nothing.

empty-shows : (a : Block j) → tuples a ≡ 0 → (v : Val j) → Shows a v → ⊥
empty-shows a e v s = by (shown a) (trans (tuples-right a (shown a) (shown-lists a)) e) (snd (snd (shown-lists a) v) s)
  where
  by : (xs : List (Val _)) → size xs ≡ 0 → v ∈ xs → ⊥
  by []       e ()
  by (_ ∷ _) ()

shows-empty : (a : Block j) → ((v : Val j) → Shows a v → ⊥) → tuples a ≡ 0
shows-empty a h = trans (sym (tuples-right a (shown a) (shown-lists a))) (by (shown a) λ v m → h v (fst (snd (shown-lists a) v) m))
  where
  by : (xs : List (Val _)) → ((v : Val _) → v ∈ xs → ⊥) → size xs ≡ 0
  by []       h = refl
  by (x ∷ xs) h = ⊥-elim (h x (inl refl))

------------------------------------------------------------------------
-- 2. What may be skipped

module _ (a b : Block j) where

  first-empty : tuples a ≡ 0 → tuples (joint a b) ≡ 0
  first-empty e = shows-empty (joint a b) λ v s → empty-shows a e v (fst (fst (joint-exact a b v) s))

  second-empty : tuples b ≡ 0 → tuples (joint a b) ≡ 0
  second-empty e = shows-empty (joint a b) λ v s → empty-shows b e v (snd (fst (joint-exact a b v) s))

  pair-is : (n m : Nat) → tuples a ≡ n → tuples b ≡ m → pair n m a b ≡ tuples (joint a b)
  pair-is zero    m       p q = sym (first-empty p)
  pair-is (suc n) zero    p q = sym (second-empty q)
  pair-is (suc n) (suc m) p q = refl

module _ (a b c : Block j) where

  private
    parts : (v : Val j) → Shows (triple a b c) v → Shows a v × (Shows b v × Shows c v)
    parts v s = let (p , q) , r = fst (triple-exact a b c v) s in p , q , r

  no-triple₁₂ : tuples (joint a b) ≡ 0 → tuples (triple a b c) ≡ 0
  no-triple₁₂ e = shows-empty (triple a b c) λ v s → let p , q , r = parts v s in empty-shows (joint a b) e v (snd (joint-exact a b v) (p , q))

  no-triple₁₃ : tuples (joint a c) ≡ 0 → tuples (triple a b c) ≡ 0
  no-triple₁₃ e = shows-empty (triple a b c) λ v s → let p , q , r = parts v s in empty-shows (joint a c) e v (snd (joint-exact a c v) (p , r))

  no-triple₂₃ : tuples (joint b c) ≡ 0 → tuples (triple a b c) ≡ 0
  no-triple₂₃ e = shows-empty (triple a b c) λ v s → let p , q , r = parts v s in empty-shows (joint b c) e v (snd (joint-exact b c v) (q , r))

  common-is : (n m k : Nat) → tuples (joint a b) ≡ n → tuples (joint a c) ≡ m → tuples (joint b c) ≡ k → common n m k a b c ≡ tuples (triple a b c)
  common-is zero    m       k       p q r = sym (no-triple₁₂ p)
  common-is (suc n) zero    k       p q r = sym (no-triple₁₃ q)
  common-is (suc n) (suc m) zero    p q r = sym (no-triple₂₃ r)
  common-is (suc n) (suc m) (suc k) p q r = refl

  ----------------------------------------------------------------------
  -- 3. All seven, and the union

  short-is : short a b c ≡ numbers-of a b c
  short-is = same P Q R (common-is _ _ _ (sym P) (sym Q) (sym R))
    where
    P = pair-is a b (tuples a) (tuples b) refl refl
    Q = pair-is a c (tuples a) (tuples c) refl refl
    R = pair-is b c (tuples b) (tuples c) refl refl
    same : {p p′ q q′ r r′ t t′ : Nat} → p ≡ p′ → q ≡ q′ → r ≡ r′ → t ≡ t′ → numbers (tuples a) (tuples b) (tuples c) p q r t ≡ numbers (tuples a) (tuples b) (tuples c) p′ q′ r′ t′
    same refl refl refl refl = refl

  in-any-is : in-any-short a b c ≡ in-any a b c
  in-any-is = cong any-of short-is

  -- So it is the length of every list of the union without repeats.
  short-right : (us : List (Val j)) → Lists (Any a b c) us → size us ≡ in-any-short a b c
  short-right us U = trans (any-right a b c us U) (sym in-any-is)
