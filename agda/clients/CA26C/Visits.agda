{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C, which nodes a search visits. An address says how to go from the root of the
-- tree to a node: `false` to the left and `true` to the right. `visited` follows the
-- reference, `trace` follows CA15E's pruned search, and `second` what CA20F reads to settle
-- the status after that. Nothing here is run by a user. `Partition` proves that the lists
-- belong to the landed functions.
module CA26C.Visits where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA15E.Prune
open import CA15E.Sound using (reference)
open import CA20F.Judge using (Priced; ends)
open import CA26C.Lists

Address : Set
Address = List Bool

------------------------------------------------------------------------
-- 1. The reference. A cut comes at a node that is visited.

visited  : {A : Set} → Nat → Decisions → Tree A → List Address
visitedC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List Address
visited m δ (ret _)        = [] ∷ []
visited m δ (choice i l r) = [] ∷ visitedC (decided i δ) m δ i l r
visited m δ fail           = [] ∷ []
visitedC (just false) m       δ i l r = map (false ∷_) (visited m δ l)
visitedC (just true)  m       δ i l r = map (true ∷_) (visited m δ r)
visitedC nothing      zero    δ i l r = []
visitedC nothing      (suc m) δ i l r = map (false ∷_) (visited m ((i , false) ∷ δ) l) ++ map (true ∷_) (visited m ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- 2. The pruned search: its nodes, and each skipped subtree with its address

record Trace (n : Nat) (A : Set) : Set where
  constructor trace-of
  field
    nodes : List Address
    skips : List (Address × Skip n A)
open Trace public

module _ {n : Nat} {A : Set} where

  lower : Bool → Address × Skip n A → Address × Skip n A
  lower b (a , u) = (b ∷ a) , u

  below : Bool → Trace n A → Trace n A
  below b t = trace-of (map (b ∷_) (nodes t)) (map (lower b) (skips t))

  both-of : Trace n A → Trace n A → Trace n A
  both-of s t = trace-of (nodes s ++ nodes t) (skips s ++ skips t)

  at-node : Trace n A → Trace n A
  at-node t = trace-of ([] ∷ nodes t) (skips t)

module _ (n : Nat) (key : Var n → ID) (k : Nat) {A : Set} where

  trace  : Nat → Decisions → Known n → Hinted n A → Trace n A
  traceC : Maybe Bool → Nat → Decisions → Known n → ID → Hinted n A → Hinted n A → Trace n A
  traceE : Checked n → Nat → Decisions → Hinted n A → Trace n A
  trace m δ s (ret v)        = trace-of ([] ∷ []) []
  trace m δ s (choice i l r) = at-node (traceC (decided i δ) m δ s i l r)
  trace m δ s fail           = trace-of ([] ∷ []) []
  trace m δ s (under cs h)   = traceE (check n k s cs) m δ h
  traceC (just false) m       δ s i l r = below false (trace m δ s l)
  traceC (just true)  m       δ s i l r = below true (trace m δ s r)
  traceC nothing      zero    δ s i l r = trace-of [] []
  traceC nothing      (suc m) δ s i l r = both-of
    (below false (traceE (check n k s (told n key k {A} i false)) m ((i , false) ∷ δ) l))
    (below true  (traceE (check n k s (told n key k {A} i true))  m ((i , true) ∷ δ) r))
  traceE refuted     m δ h = trace-of [] (([] , skip m δ h) ∷ [])
  traceE (open-as s) m δ h = trace m δ s h

------------------------------------------------------------------------
-- 3. The skipped subtrees, searched by the reference

module _ {n : Nat} {A : Set} where

  within : Address × Skip n A → List Address
  within (a , u) = map (a ++_) (visited (fuel u) (decisions u) (erase (subtree u)))

  -- All of them, to the end
  revisits : List (Address × Skip n A) → List Address
  revisits []       = []
  revisits (p ∷ ps) = within p ++ revisits ps

  -- After a cut nothing more is asked.
  unless-cut : Status → List Address → List Address
  unless-cut cut       as = []
  unless-cut exhausted as = as

  -- What CA20F's `settle` searches: not where the evidence covers a subtree, and nothing
  -- after the first one that is cut
  settling : Priced → List (Address × Skip n A) → List Address
  settling-one : Bool → Priced → Address × Skip n A → List (Address × Skip n A) → List Address
  settling js []       = []
  settling js (p ∷ ps) = settling-one (ends js (snd p)) js p ps
  settling-one true  js p ps = settling js ps
  settling-one false js p ps = within p ++ unless-cut (status (reference (snd p))) (settling js ps)

  -- What `finish` searches after the report, where the walked part has the status `w`
  second : Priced → Status → List (Address × Skip n A) → List Address
  second js w ps = unless-cut w (settling js ps)
