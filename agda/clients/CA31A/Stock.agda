{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A, what a reader of the guide writes to ask section 6's connector problem of
-- CA19F.Certified. Parts 1 and 2 are the guide's own equations and its `ask`. The rest is new.
-- `doc/reports/REPORT-CA31A.md` counts these lines.
module CA31A.Stock where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Link.Certify
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled; coin-links)
open import CA19F.HandOver using (hand-over)
open import CA19F.Certified

------------------------------------------------------------------------
-- 1. The guide's problem: a run of t from at most b pieces of length one and c of length three.
-- In `joined` each long piece needs one unit of connector.

fit : Nat → Nat → Nat → Pair
fit t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + (y + (y + y)))) (pair x y))

joined : Nat → Nat → Nat → Pair
joined t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + ((y + (y + y)) + y))) (pair x y))

-- The changed charge: two units of connector
heavy : Nat → Nat → Nat → Pair
heavy t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + ((y + (y + y)) + (y + y)))) (pair x y))

unquoteDecl fitᴸ fitᴱ R-fit = certify coin-links (quote fit) fitᴸ fitᴱ R-fit
unquoteDecl joinedᴸ joinedᴱ R-joined = certify R-fit (quote joined) joinedᴸ joinedᴱ R-joined
unquoteDecl heavyᴸ heavyᴱ R-heavy = certify R-joined (quote heavy) heavyᴸ heavyᴱ R-heavy

------------------------------------------------------------------------
-- 2. The guide's call, an ordinary search

ask : (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → (t b c fuel : Nat) → Outcome (Nat × Nat)
ask f t b c fuel = search fuel [] (observePair (f (left []) (numᴸ t) (numᴸ b) (numᴸ c)))

------------------------------------------------------------------------
-- 3. The offers, one line for each problem

unquoteDecl fit-offer = hand-over R-fit (quote fit) fit-offer
unquoteDecl joined-offer = hand-over R-joined (quote joined) joined-offer
unquoteDecl heavy-offer = hand-over R-heavy (quote heavy) heavy-offer

------------------------------------------------------------------------
-- 4. The evidence, once for all numbers

Three : Ctx
Three = ∅ ▸ nat ▸ nat ▸ nat

numbers : Nat → Nat → Nat → Envᴸ Three
numbers t b c = ((tt , numᴸ t) , numᴸ b) , numᴸ c

-- The guide's `ask` gives its program `left []`. The same supply here makes both one search tree.
start : Supply
start = left []

-- The arguments are numerals.
drawn : (t b c : Nat) → Drawn-all Three (numbers t b c)
drawn t b c = ((tt , a-numeral t refl) , a-numeral b refl) , a-numeral c refl

-- Each `bind` draws from an argument down to zero: `x` from b and `y` from c.
joined-chain : (t b c : Nat) → Chain-offer joined-offer start (numbers t b c)
joined-chain t b c = an-upTo _ b refl , an-upTo _ c refl , tt

-- The evidence is about the draws and not about the test. So another charge needs no other.
fit-chain : (t b c : Nat) → Chain-offer fit-offer start (numbers t b c)
fit-chain = joined-chain

heavy-chain : (t b c : Nat) → Chain-offer heavy-offer start (numbers t b c)
heavy-chain = joined-chain

------------------------------------------------------------------------
-- 5. The calls, with a budget k for the solver: a fresh one, and one after decisions

module _ (k t b c fuel : Nat) where

  ask-fit ask-joined ask-heavy : Outcome (Nat × Nat)
  ask-fit    = ask-chain fit-offer start (numbers t b c) (drawn t b c) (fit-chain t b c) k fuel
  ask-joined = ask-chain joined-offer start (numbers t b c) (drawn t b c) (joined-chain t b c) k fuel
  ask-heavy  = ask-chain heavy-offer start (numbers t b c) (drawn t b c) (heavy-chain t b c) k fuel

  fit-after joined-after heavy-after : Decisions → Outcome (Nat × Nat)
  fit-after    = ask-chain-after fit-offer start (numbers t b c) (drawn t b c) (fit-chain t b c) k fuel
  joined-after = ask-chain-after joined-offer start (numbers t b c) (drawn t b c) (joined-chain t b c) k fuel
  heavy-after  = ask-chain-after heavy-offer start (numbers t b c) (drawn t b c) (heavy-chain t b c) k fuel

------------------------------------------------------------------------
-- 6. Decisions without the names of the choices. Yes to a question takes the number that it
-- offers, and no goes on to the next smaller one. They are answered in the search's order.

data Answer : Set where
  yes no : Answer

answered : {A : Set} → List Answer → Tree A → Decisions
answered (yes ∷ as) (choice i l r) = (i , false) ∷ answered as l
answered (no ∷ as)  (choice i l r) = (i , true) ∷ answered as r
answered _          _              = []

joined-given : (k t b c fuel : Nat) → List Answer → Outcome (Nat × Nat)
joined-given k t b c fuel as = joined-after k t b c fuel (answered as (tree joined-offer start (numbers t b c)))
