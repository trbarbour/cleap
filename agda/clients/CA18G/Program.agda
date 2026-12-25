{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18G, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. It imports Agda.Builtin.Strict through CA14G, CA17C and CA17D, so no
-- module of the verified core may import it. The searches and their loops are those of
-- these steps, unchanged. A request is `<engine><member><demand> <s> <w> <t> <θ> <k> <q>`:
--
--   engine  k CA14G's search that keeps   b its search that begins again, tree built anew
--           w CA17C's switching search with threshold θ, its seed the shape
--           s the same, but its seed is the root
--           x the same, its seed the shape, but its builder has the root and returns it
--           l, c  CA17D's search that keeps, with lists and with compressed stores
--   member  a an answer on every tail   l on the last tail only
--   demand  CA14G's v, r and s; for l and c CA17D's v and 1
--   s, w, t the shape; the first limit is 0, and each later one is higher by one
--   k, q    as in CA14G; for l and c the number of answers asked for at a time, at least 1
--
-- No proof is imported.
module CA18G.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (nat)
open import CA14G.Machine using (module Keep)
open import CA14G.Program using (module Loops; keeps; repeats; repeating)
open import CA14G.Machine using (module Again)
open import CA17C.Program using (Mark; switches)
open import CA17C.Switch using (start)
import CA17D.Program as D
open import CA18G.Workloads
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

begin : Mark → Char → Char → Shape → (θ k q : Nat) → String
begin mark 'k' d x θ k q = Loops.perform nat (keeps false) k q d (Keep.search′ 0 (Keep.start 0 [] (sustained x)))
begin mark 'b' d x θ k q = Loops.perform nat (repeats false build) k q d (repeating 0 0 (tail x) (Again.start 0 [] (sustained x)))
  where
  build : Nat → Tree Nat
  build t = sustained (shape (stem x) (levels x) t (paying x))
begin mark 'w' d x θ k q = Loops.perform nat (switches mark sustained θ) k q d (start sustained [] 0 x)
begin mark 's' d x θ k q = Loops.perform nat (switches mark (λ t → t) θ) k q d (start (λ t → t) [] 0 (sustained x))
begin mark 'x' d x θ k q = shareᴸ (sustained x) λ root → Loops.perform nat (switches mark (λ (_ : Shape) → root) θ) k q d (start (λ _ → root) [] 0 x)
begin mark 'l' d x θ (suc k) q = D.Loops.perform nat D.lists (suc k) q d (D.Engine.opening D.lists 0 (sustained x))
begin mark 'c' d x θ (suc k) q = D.Loops.perform nat D.compressed (suc k) q d (D.Engine.opening D.compressed 0 (sustained x))
begin mark _   d x θ k q = "not a request\n"

member : Char → Maybe Bool
member 'a' = just true
member 'l' = just false
member _   = nothing

program : Mark → String → String
program mark input = read (primStringToList input)
  where
  -- A slice of zero transitions would never end.
  go : Char → Maybe Bool → Char → Maybe (List Nat) → String
  go e (just b) d (just (s ∷ w ∷ t ∷ θ ∷ k ∷ suc q ∷ [])) = begin mark e d (shape s w t b) θ k (suc q)
  go _ _        _ _                                       = "not a request\n"

  read : List Char → String
  read (e ∷ m ∷ d ∷ ' ' ∷ cs) = go e (member m) d (D.numbers 5 cs)
  read _                      = "not a request\n"
