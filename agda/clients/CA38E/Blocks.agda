{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38E, for CA27F's blocks. What CA37F's search finds goes into the book as it is (`found-certified`). With fewer than five blocks the book
-- stays empty (`too-few`).
module CA38E.Blocks where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA35D.Right using (All-in)
open import CA36E.Quads using (Five ; five)
open import CA37E.Blocks using (singles ; pairs ; triples ; fours ; missed)
open import CA37F.Anchor using (Found ; found ; five-members ; shares)
open import CA37F.Right using (Differ ; list-of) renaming (module Of to Anchored)
open import CA38E.Evidence
open import CA38E.Subsets using (bit ; many)
import CA38E.Right as Right

private variable
  n : Nat

module Of (j : Nat) = Right.General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

open Of public using (Certified ; Good)

module _ {j n : Nat} (as : Family (Block j) n) where

  -- The five blocks as one, and CA37F's theorem about them: `five-is-right` and `search-right` give the two premises.
  found-certified : (f : Found n) → (shares f ≤ tuples (Anchored.five-as-one j as (five-members f))) × Differ (list-of (five-members f)) → Certified j as (entry f)
  found-certified (found (five a b c e o) k) (below , different) =
    Of.certified j as (a ∷ b ∷ c ∷ e ∷ o ∷ []) refl different (Anchored.five-as-one j as (five a b c e o)) in-all (suc k) below
    where
    in-all : (v : Val j) → Shows (Anchored.five-as-one j as (five a b c e o)) v → All-in (λ i → Shows (at as i) v) (a ∷ b ∷ c ∷ e ∷ o ∷ [])
    in-all v s = let t , p₅ = out s ; r , p₄ = out t ; q , p₃ = out r ; p₁ , p₂ = out q in p₁ , p₂ , p₃ , p₄ , p₅ , tt
      where
      out : {x y : Block j} → Shows (joint x y) v → Shows x v × Shows y v
      out {x} {y} = fst (joint-exact x y v)

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where

    -- One entry, one pivot, and what the sum misses
    in-order : (b : Book n) → Good j as b → (single b ≤ best b) × (best b ≤ missed as us)
    in-order b g = Right.single-below b (only-size b (snd g)) , Of.best-below j as us U b g
      where
      only-size : (b : Book n) → All-in (Certified j as) b → All-in (λ x → many (fst x) ≡ 5) b
      only-size []      _        = tt
      only-size (x ∷ b) (c , cs) = fst c , only-size b cs

    may-be-added : (b : Book n) → Good j as b → (singles as + triples as) + best b ≤ (size us + pairs as) + fours as
    may-be-added = Of.with-best j as us U

    so-far : (es : List (Entry n)) → All-in (Certified j as) es → (singles as + triples as) + best (take-in es []) ≤ (size us + pairs as) + fours as
    so-far = Of.so-far j as us U

-- Zero to four blocks have no five.
too-few : {j n : Nat} → n ≤ 4 → (as : Family (Block j) n) (b : Book n) → Good j as b → b ≡ []
too-few         h as []            _ = refl
too-few {j} {n} h as ((S , _) ∷ _) (_ , ((five-of-them , _) , _)) = ⊥-elim (no-five (many S) (≤-trans (many S) n 4 (at-most-all S) h) five-of-them)
  where
  step : (b : Bool) (a c : Nat) → a ≤ c → bit b + a ≤ suc c
  step true  a c p = p
  step false zero    c p = tt
  step false (suc a) c p = ≤-trans a (suc a) c (up a) p
    where
    up : (a : Nat) → a ≤ suc a
    up zero    = tt
    up (suc a) = up a
  at-most-all : {n : Nat} (S : Val n) → many S ≤ n
  at-most-all {zero}  _       = tt
  at-most-all {suc n} (S , b) = step b (many S) n (at-most-all S)
  no-five : (a : Nat) → a ≤ 4 → a ≡ 5 → ⊥
  no-five 5 ()
  no-five 0 _ ()
  no-five 1 _ ()
  no-five 2 _ ()
  no-five 3 _ ()
  no-five 4 _ ()
  no-five (suc (suc (suc (suc (suc (suc _)))))) ()
