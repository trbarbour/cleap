{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19B, draws that depend on earlier draws. A plan splits on a bit and goes on differently
-- on the two sides, and ends in blocks of CA14C's kind: a fixed word of draws, then guards.
-- `tree` is what the search runs. `branches` lists the blocks with the bits that lead to them,
-- and `observed` says what the store gives for each one. No search is in that second account.
module CA19B.Plan where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need)
open import CA19B.Told

private variable
  A : Set

------------------------------------------------------------------------
-- Plans and their trees

data Plan (A : Set) : Set where
  block : (n : Nat) → Keys n → Guards n → (Bits n → A) → Plan A
  split : ID → Plan A → Plan A → Plan A                  -- `false` first

tree : Plan A → Tree A
tree (block n ks gs g) = program n ks gs g
tree (split i p q)     = choice i (tree p) (tree q)

------------------------------------------------------------------------
-- Branches. Each one has rows of its own length. The bits of the route aren't in the row.

Route : Set
Route = List (ID × Bool)                                 -- the first split first

record Branch (A : Set) : Set where
  constructor branch
  field
    route  : Route
    width  : Nat
    keys   : Keys width
    guards : Guards width
    result : Bits width → A
open Branch public

via : ID → Bool → Branch A → Branch A
via i b (branch r n ks gs g) = branch ((i , b) ∷ r) n ks gs g

branches : Plan A → List (Branch A)
branches (block n ks gs g) = branch [] n ks gs g ∷ []
branches (split i p q)     = map (via i false) (branches p) ++ map (via i true) (branches q)

------------------------------------------------------------------------
-- Along a route: nothing if a bit is against an earlier decision, else how many keys were
-- open and what is decided at its end.

Entry : Set
Entry = Maybe (Nat × Decisions)

one-more : Entry → Entry
one-more nothing        = nothing
one-more (just (t , δ)) = just (suc t , δ)

only-if : Bool → Entry → Entry
only-if true  e = e
only-if false e = nothing

enter  : Decisions → Route → Entry
enterC : Maybe Bool → Decisions → ID → Bool → Route → Entry
enter δ []            = just (zero , δ)
enter δ ((i , b) ∷ r) = enterC (decided i δ) δ i b r
enterC (just c) δ i b r = only-if (same-bit c b) (enter δ r)
enterC nothing  δ i b r = one-more (enter ((i , b) ∷ δ) r)

------------------------------------------------------------------------
-- What the store gives for a branch, and for all of them in order

none : Outcome A
none = outcome [] exhausted

entered : Entry → Nat → (n : Nat) → Keys n → Guards n → (Bits n → A) → Outcome A
entered nothing        f n ks gs g = none
entered (just (t , δ)) f n ks gs g = paid (t + need n δ ks) f (map g (solved n δ ks gs))

observed : Nat → Decisions → Branch A → Outcome A
observed f δ β = entered (enter δ (route β)) f (width β) (keys β) (guards β) (result β)

all-observed : Nat → Decisions → List (Branch A) → Outcome A
all-observed f δ []       = none
all-observed f δ (β ∷ βs) = join (observed f δ β) (all-observed f δ βs)

from-store : Nat → Decisions → Plan A → Outcome A
from-store f δ p = all-observed f δ (branches p)

------------------------------------------------------------------------
-- The first conditional draw: `x`, and `y` only after `true`

conditional : ID → ID → Guards 0 → A → Guards 1 → (Bool → A) → Plan A
conditional x y gs early hs late = split x (block 0 tt gs λ _ → early) (block 1 (y , tt) hs λ ρ → late (fst ρ))
