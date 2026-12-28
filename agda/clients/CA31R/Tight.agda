{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R, what computes, second part: the client with CA31D's limits. The rounds are CA30R's
-- three, and a new one with the triples that can still make the upper limit smaller, one for each
-- member. So every member gets its first triple before any gets a second one, and the choice of
-- the second one knows the answer of the first.
--   The new round comes last, until it has no question left. The caller says which rounds come
-- before: `three-first` has CA30R's three, and is never worse than CA31E's client with the same
-- solves. `upper-first` has the new round once before CA30R's triples, which are for the lower
-- limit.
--
-- The plan is made again at each checkpoint, for the ledger of the moment.

module CA31R.Tight where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan using (Plan ; in-order)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; triple ; module Solve)
open import CA31D.Two using (Near ; Wanted ; earlier ; later ; near ; discount-of ; all-wanted ; two-limits)
open import CA31E.Resume using (Round ; first ; second ; third ; questions ; unasked)
open import CA31R.Client

private variable
  m n : Nat

-- CA31D's limits for the plan that fits the ledger
bounds : Family Nat n → Ledger n → Limits
bounds ns t = two-limits ns t (planned t)

-- For each member the triple with the best promise, if one promises more than the best choice so
-- far. The first member of the plan comes first.
one-each : Family Nat n → Ledger n → List (Question n)
one-each {n} ns t = along (in-order (planned t) (everyone n)) []
  where
  for-member : Var n → List (Near n) → List (Question n) → List (Question n)
  for-member x as qs = first-of (all-wanted ns t x (discount-of t as) as)
    where
    first-of : List (Wanted n) → List (Question n)
    first-of []      = qs
    first-of (w ∷ _) = triple (earlier w) (later w) x ∷ qs

  along : Family (Var n) m → List (Question n) → List (Question n)
  along {zero}  _        qs = qs
  along {suc m} (ps , x) qs = along ps (for-member x (near t ps x) qs)

data Step : Set where
  as-before : Round → Step
  for-upper : Step

asked-in : Family Nat n → Step → Ledger n → List (Question n)
asked-in ns (as-before r) = questions ns r
asked-in ns for-upper     = one-each ns

three-first upper-first : List Step
three-first = as-before first ∷ as-before second ∷ as-before third ∷ []
upper-first = as-before first ∷ as-before second ∷ for-upper ∷ as-before third ∷ []

module Tight {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where

  open Clients Step (unasked ns) public
  open Between (bounds ns) (asked-in ns) (one-each ns) period public hiding (opened)
  open Given (Solve.solved meet number xs ns) public

  start : Client
  start = next steps (fresh ns) (bounds ns (fresh ns))

-- The single members are numbered once, when the client is opened, and not paid from the parts.
module Opened {X : Set} (meet : X → X → X) (number : X → Nat) (steps : List Step) (period : Maybe Nat) where

  after-parts : List Nat → Family X n → Limits
  after-parts {n} as xs = from (each number xs)
    where
    from : Family Nat n → Limits
    from ns = T.best (fst (T.add-all as (T.start , 0)))
      where
      module T = Tight meet number xs ns steps period

module Blocks {j : Nat} = Opened {Block j} joint tuples
