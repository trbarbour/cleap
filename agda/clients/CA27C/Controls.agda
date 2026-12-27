{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C, the smallest cases that part the ways to spend two solver budgets.
module CA27C.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known; looked)
open import CA19F.Client using (Route; hints-for; plain; route; tree; report-at)
open import CA15E.Sound using (nodes)
open import CA19F.Queries using (change-offer; wider-offer)
open import CA27C.Use
open import CA27C.Right renaming (nodes to nodes-at)

-- `wider`: a payment of 0 from x + 2 y, where y is 2 at most, x is 0, and a third draw up
-- to 1 is not used. There is fuel for 2 choices.
module Wider where

  told-by : Nat → Told
  told-by k = told (asked wider-offer [] ((((tt , numᴸ 0) , numᴸ 1) , numᴸ 0) , numᴸ 2) k 2)

  here-route : Route
  here-route = route wider-offer [] ((((tt , numᴸ 0) , numᴸ 1) , numᴸ 0) , numᴸ 2)

-- `change`: a payment of 0 from x + 2 y, where x is 2 at most and y is 1 at most
module Change where

  asked-at : (k m : Nat) → Told × List (Nat × Nat)
  asked-at k m = told r , list r
    where r = asked change-offer [] (((tt , numᴸ 0) , numᴸ 2) , numᴸ 1) k m

  here-route : Route
  here-route = route change-offer [] (((tt , numᴸ 0) , numᴸ 2) , numᴸ 1)

-- Nodes that a budget visits, constraints that it looks at, and the nodes of two ways to
-- spend two budgets
nodes-on looks-on : Route → (m k : Nat) → Nat
nodes-on (hints-for t P) m k = nodes-at m t P k
nodes-on plain           m k = 0
looks-on (hints-for t P) m k = looked (report-at k m t P)
looks-on plain           m k = 0

early-on both-on : Route → (m k l : Nat) → Nat
early-on (hints-for t P) m k l = early-nodes m t P k l
early-on plain           m k l = 0
both-on (hints-for t P) m k l = both-nodes m t P k l
both-on plain           m k l = 0

------------------------------------------------------------------------
-- 1. A larger budget knows less: 1 tells the status and 2 doesn't. It visits fewer nodes
-- and looks at more constraints.

one-tells : Wider.told-by 1 ≡ it-is exhausted
one-tells = refl

two-is-silent : Wider.told-by 2 ≡ not-known
two-is-silent = refl

fewer-nodes : (nodes-on Wider.here-route 2 1 ≡ 12) × (nodes-on Wider.here-route 2 2 ≡ 7)
fewer-nodes = refl , refl

more-looks : (looks-on Wider.here-route 2 1 ≡ 9) × (looks-on Wider.here-route 2 2 ≡ 10)
more-looks = refl , refl

-- One search with both budgets knows less than each of the two.
sum-is-silent : told (single wider-offer [] ((((tt , numᴸ 0) , numᴸ 1) , numᴸ 0) , numᴸ 2) 1 1 2) ≡ not-known
sum-is-silent = refl

-- The combined reply tells, whichever comes first, and its list has each answer once.
combined : (k l : Nat) → Told × List (Nat × Nat)
combined k l = told r , list r
  where r = early wider-offer [] ((((tt , numᴸ 0) , numᴸ 1) , numᴸ 0) , numᴸ 2) k l 2

both-orders : (combined 1 2 ≡ (it-is exhausted , (0 , 0) ∷ [])) × (combined 2 1 ≡ (it-is exhausted , (0 , 0) ∷ []))
both-orders = refl , refl

-- The larger budget first is dearer than the smaller alone, because it doesn't tell.
larger-first-loses : (early-on Wider.here-route 2 2 1 ≡ 19) × (nodes-on Wider.here-route 2 1 ≡ 12)
larger-first-loses = refl , refl

------------------------------------------------------------------------
-- 2. The larger budget first is cheaper than the smaller alone, if it tells.

larger-tells : (Change.asked-at 1 3 ≡ (it-is exhausted , (0 , 0) ∷ [])) × (Change.asked-at 2 3 ≡ (it-is exhausted , (0 , 0) ∷ []))
larger-tells = refl , refl

larger-first-wins : (early-on Change.here-route 3 2 1 ≡ 8) × (nodes-on Change.here-route 3 1 ≡ 12)
larger-first-wins = refl , refl

fewer-looks : (looks-on Change.here-route 3 1 ≡ 16) × (looks-on Change.here-route 3 2 ≡ 12)
fewer-looks = refl , refl

always-both : (both-on Change.here-route 3 2 1 ≡ 20) × (both-on Wider.here-route 2 2 1 ≡ 19)
always-both = refl , refl

------------------------------------------------------------------------
-- 3. Two fuels aren't about the same outcome. With fuel for 2 choices the status is known to
-- be cut, and there is no answer. With one more it is exhausted, and there is one.

fuel-2 : Change.asked-at 1 2 ≡ (it-is cut , [])
fuel-2 = refl

-- Without the type, the first known status would be `cut` for the list of the other fuel.
mixed : either (fst (Change.asked-at 1 2)) (fst (Change.asked-at 1 3)) ≡ it-is cut
mixed = refl

-- A budget of zero knows, and visits what the ordinary search visits.
zero-budget : (Wider.told-by 0 ≡ it-is exhausted) × (nodes-on Wider.here-route 2 0 ≡ nodes 2 [] (tree wider-offer [] ((((tt , numᴸ 0) , numᴸ 1) , numᴸ 0) , numᴸ 2)))
zero-budget = refl , refl
