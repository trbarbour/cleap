{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29D, the theorems for CA27F's blocks. The blocks are aligned: all select the same
-- number of names, and what two of them have in common is what their joint block shows, with
-- the names of the two kept apart. Each weight of an edge is the number of that joint block.
module CA29D.OfBlocks where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Exact using (module General)
open import CA29D.Forest

module Limits {j : Nat} = General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

open Limits public using (Some ; Connected ; Two)

module _ {j n : Nat} (F : Forest n) (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some as) us) where
  open Blocks {j}

  -- Union + edges ≤ blocks ≤ union + pairs
  forest-inequalities : (size us + edges F as ≤ singles as) × (singles as ≤ size us + pairs as)
  forest-inequalities = Limits.upper F as us U , Limits.lower as us U

  union-between : (at-least as ≤ size us) × (size us ≤ at-most F as)
  union-between = Limits.between F as us U

  -- The upper limit is the number just when the blocks that show a tuple are connected, for each tuple.
  at-most-exact : (size us ≡ at-most F as) ⇔ ((v : Val j) → Connected F as v)
  at-most-exact = Limits.upper-exact F as us U

  -- The lower one just when no tuple is in three blocks, as a sum. Then the subtraction is exact too.
  pairs-exact : (singles as ≡ size us + pairs as) ⇔ ((v : Val j) → Two as v)
  pairs-exact = Limits.lower-exact as us U

  at-least-exact : ((v : Val j) → Two as v) → at-least as ≡ size us
  at-least-exact = Limits.at-least-exact as us U

  all-choices : size us ≡ exactly as
  all-choices = Limits.exactly-right as us U

-- There is such a list.
union-of : {j n : Nat} (as : Family (Block j) n) → Σ (List (Val j)) (Lists (Some as))
union-of = Limits.union
