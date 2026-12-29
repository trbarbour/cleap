{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E, the theorems for CA27F's blocks, with hidden names and all three kinds of conditions. The
-- first part, that the tuples of a block are closed, is `block-closed` in CA34E.Closed.
--
-- * `block-limit`: the upper limit of CA33E's interval is the smallest of the four triples.
-- * `block-zero`: it is 0 only if a triple is empty.
-- * `block-alone`: with nothing in all four, a block has at least as many tuples of its own as any triple
--   in it, if two other triples in it aren't empty. This holds by itself, so it is no new test.
-- * `no-such-blocks`: numbers that force 0 with four triples that aren't empty are of no four blocks.
module CA34E.Right where

open import Kics.Base
open import Kics.Bag using (trans ; sym ; subst)
open import Kics.Runtime using (_≤_)
open import CA15C.Finite using (val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (highest)
open import CA32P.Escape using (p₁ ; p₂ ; p₃ ; p₄)
open import CA33E.Interval
open import CA33E.Right using (module OfBlocks)
open import CA34E.Closed
open import CA34E.Four

third-laws : (j : Nat) → Laws (third j)
third-laws j = record
  { first  = third-first j
  ; second = λ x y z → trans (third-same j {x} {x} {z} {z} refl refl (third-swap j x y z)) (third-first j y x z)
  ; last   = λ x y z → trans (third-same j {x} {x} {y} {y} refl refl (trans (third-later j x y z) (third-swap j x z y))) (third-first j z x y) }

module Blocks {j : Nat} = Four (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right (third j) (third-laws j) block-closed

module _ {j : Nat} (as : Family (Block j) 4) where

  private
    a = at as p₁
    b = at as p₂
    c = at as p₃
    e = at as p₄

  numbers-of : Proper
  numbers-of = OfBlocks.numbers a b c e
  open Proper numbers-of

  block-limit : highest (four-limits numbers-of) ≡ Blocks.smallest-triple {j} numbers-of
  block-limit = Blocks.upper-limit a b c e

  block-zero : 1 ≤ wxy → 1 ≤ wxz → 1 ≤ wyz → 1 ≤ xyz → 1 ≤ highest (four-limits numbers-of)
  block-zero = Blocks.zero-open a b c e

  block-alone : tuples (joint (joint (joint a b) c) e) ≡ 0 → 1 ≤ wxz → 1 ≤ wyz → (wx + (wy + wz)) + wxy ≤ w + (wxy + (wxz + wyz))
  block-alone = Blocks.singleton a b c e

  no-such-blocks : (n : Proper) → highest (four-limits n) ≡ 0 → 1 ≤ Blocks.smallest-triple {j} n → numbers-of ≡ n → ⊥
  no-such-blocks n h l refl = subst (1 ≤_) (trans (sym block-limit) h) l
