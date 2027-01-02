{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, the part that runs for CA27F's blocks. What two blocks have in common is solved once. From CA35F's form of the solution comes the number,
-- and also a small block that shows the same tuples: a name for each position and one for each free bit. So hidden names and conditions aren't carried
-- into the next solve, and no choice of members is solved again to be counted.
module CA37G.Packed where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; block ; joint ; tuples ; moved ; power-of) renaming (newer to of-block)
open import CA29D.Forest using (Family)
open import CA35F.Solved using (Solved ; solved ; free ; solve-block ; each-name ; links)
open import CA37G.Walk

private variable
  j n : Nat

packed : Solved j → Block j
packed {j} (solved c r) = block (j + c) (moved (of-block c j) j (each-name j)) (links c j j r (each-name j))

counted : Maybe (Solved j) → Maybe (Block j × Nat)
counted nothing  = nothing
counted (just S) = just (packed S , power-of (free S))

-- `nothing`: no tuple is in both.
meet-blocks : Block j → Block j → Maybe (Block j × Nat)
meet-blocks a b = counted (solve-block (joint a b))

open module Of-blocks {j : Nat} = Walk (meet-blocks {j}) public

with-one : {A : Set} → Maybe A → List A → List A
with-one nothing  ms = ms
with-one (just m) ms = m ∷ ms

-- Each block is solved once by itself. One that shows nothing is left out. The newest one comes first.
members : Family (Block j) n → List (Block j × Nat)
members {n = zero}  _        = []
members {n = suc n} (as , a) = with-one (counted (solve-block a)) (members as)

-- The beginning, from limits that are known, and a list of budgets
started : (low high : Nat) → Family (Block j) n → State
started l h as = begin l h (members as)

-- With no limits known: at least 0, and at most all blocks together. CA37G.Capped has another beginning, with an upper limit of at most 2^j.
unknown : Family (Block j) n → State
unknown {j} as = from (members as)
  where
  from : List (Block j × Nat) → State
  from ms = begin 0 (total ms) ms

turns : List Nat → State {j} → State {j}
turns []       S = S
turns (g ∷ gs) S = turns gs (turn g S)
