{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28D, the part that runs: CA26G's `updates` and `further` in one pass. Each path that ran
-- out of fuel goes on once. What it comes to is one list, in the order of the paths: a path that
-- finished, or a path that stopped again. Both of CA26G's lists are read off that one, and so are
-- the longer routes. Where nobody asks for rows, no row's number is made. No proof is here.
module CA28D.Fused where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice ; ID ; decided)
open import CA14C.Program using (Keys ; map)
open import CA18D.Word using (need)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA23H.Page using (halves)
open import CA26G.Update using (Stop ; stop ; route ; given ; key ; left ; right ; behind ; below ; Change ; at-rows)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What a path comes to. A finished path has a value or none, so by its type it can't be halted.

data Event (A : Set) : Set where
  finished : Route → Maybe A → Event A
  stopped  : Stop A → Event A

under : Route → Event A → Event A
under r (finished r′ v) = finished (r ++ r′) v
under r (stopped s)     = stopped (below r s)

events  : Nat → Decisions → Tree A → List (Event A)
eventsC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List (Event A)
events f δ (ret v)        = finished [] (just v) ∷ []
events f δ fail           = finished [] nothing ∷ []
events f δ (choice i l r) = eventsC (decided i δ) f δ i l r
eventsC (just false) f       δ i l r = events f δ l
eventsC (just true)  f       δ i l r = events f δ r
eventsC nothing      zero    δ i l r = stopped (stop [] δ i l r) ∷ []
eventsC nothing      (suc f) δ i l r = map (under ((i , false) ∷ [])) (events f ((i , false) ∷ δ) l) ++ map (under ((i , true) ∷ [])) (events f ((i , true) ∷ δ) r)

-- One stopped path goes on with `g` units. This is the only place where the tree below it is entered.
onward : Nat → Stop A → List (Event A)
onward g s = eventsC nothing g (given s) (key s) (left s) (right s)

all-onward : Nat → List (Stop A) → List (Event A)
all-onward g ss = each ss λ s → map (under (route s)) (onward g s)

------------------------------------------------------------------------
-- 2. The two lists that are read off

kind-of : Maybe A → Kind A
kind-of (just v) = won v
kind-of nothing  = lost

done : List (Event A) → List (End A)
done []                  = []
done (finished r v ∷ es) = (r , kind-of v) ∷ done es
done (stopped _ ∷ es)    = done es

still : List (Event A) → List (Stop A)
still []                  = []
still (finished _ _ ∷ es) = still es
still (stopped s ∷ es)    = s ∷ still es

record News (A : Set) : Set where
  constructor news-of
  field
    new  : List (End A)      -- one entry for each path that finished, however many rows it has
    kept : List (Stop A)     -- what the next units need
open News public

-- `es` is an argument, so that both fields read the same list.
split : List (Event A) → News A
split es = news-of (done es) (still es)

news : Nat → List (Stop A) → News A
news g ss = split (all-onward g ss)

-- One increase of fuel after the other
sequence : List Nat → List (Stop A) → List (News A)
sequence []       ss = []
sequence (g ∷ gs) ss = go (news g ss)
  where
  go : News _ → List (News _)
  go n = n ∷ sequence gs (kept n)

------------------------------------------------------------------------
-- 3. Rows, for a caller who wants them. A longer route isn't a result, so it has a function of its
-- own. It needs nothing but the paths that are kept.

rerouted : Stop A → End A
rerouted s = route s , halted

rows-of : (m : Nat) → Keys m → Decisions → List (End A) → List (Change A)
rows-of m ws δ = at-rows m ws δ (halves (need m δ ws))

new-rows : (m : Nat) → Keys m → Decisions → News A → List (Change A)
new-rows m ws δ n = rows-of m ws δ (new n)

route-only : (m : Nat) → Keys m → Decisions → News A → List (Change A)
route-only m ws δ n = rows-of m ws δ (map rerouted (kept n))
