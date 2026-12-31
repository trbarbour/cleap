{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37E, for CA27F's blocks: what one more solve, of five blocks together, says about singles - pairs + triples - fours.
--
-- * If the five share something, the sum is below the union by at least that number (`too-small`). So then it isn't the number of the union.
-- * If no choice of five shares anything, the sum is the union (`right-if-none`).
-- * For exactly five blocks the sum and that number are the union (`one-solve`).
module CA37E.Blocks where

open import Kics.Base
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (never ; ≤-cancel)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; module Sums)
import CA29D.OfBlocks as D
open import CA33D.Fourth using (module AllTriples)
open import CA36E.Fifth using (module AllFours)
open import CA36E.Quads using (Five)
open import CA37E.Rows public using (Among ; the-five)
import CA37E.Rows as Rows

private variable
  j n : Nat

module _ {j : Nat} where
  open Sums {Block j} joint tuples public using (singles ; pairs)
  open AllTriples {Block j} joint tuples public using (triples)
  open AllFours {Block j} joint tuples public using (fours)
  open Rows.General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right public
    using (times ; missed ; of-five ; excess ; five-below ; five-exact ; all-empty)

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) where

  -- How far the sum is below the union
  misses : (singles as + triples as) + missed as us ≡ (size us + pairs as) + fours as
  misses = excess as us U

  too-small : (f : Five n) → Among f → (singles as + triples as) + tuples (of-five as f) ≤ (size us + pairs as) + fours as
  too-small = five-below as us U

  never-right : (f : Five n) → Among f → (v : Nat) → tuples (of-five as f) ≡ suc v → singles as + triples as ≡ (size us + pairs as) + fours as → ⊥
  never-right f p v e h = no (≤-cancel S (suc v) 0 (subst (S + suc v ≤_) (plus-none S) (subst (S + suc v ≤_) (sym h) (subst (λ k → S + k ≤ (size us + pairs as) + fours as) e (too-small f p)))))
    where
    S = singles as + triples as
    plus-none : (a : Nat) → a ≡ a + 0
    plus-none zero    = refl
    plus-none (suc a) = cong suc (plus-none a)
    no : suc v ≤ 0 → ⊥
    no ()

  right-if-none : ((f : Five n) → Among f → tuples (of-five as f) ≡ 0) → singles as + triples as ≡ (size us + pairs as) + fours as
  right-if-none = all-empty as us U

one-solve : (as : Family (Block j) 5) (us : List (Val j)) → Lists (D.Some as) us → (singles as + triples as) + tuples (of-five as the-five) ≡ (size us + pairs as) + fours as
one-solve = five-exact
