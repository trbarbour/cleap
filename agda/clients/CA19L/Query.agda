{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19L, a generated query that searches one tree again and again. CA10F's `loose n` is
-- a pair of two numbers with separate draws. Its tree is that of the first number with the
-- tree of the second one below every answer. So the second tree is met once for each first
-- number, each time after other decisions. Nothing here is written for a cache.
module CA19L.Query where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import Kics.Runtime
open import Kics.Examples using (observeNat)
open import CA10F.Workload using (independent ; full ; program ; tree ; firstᴸ ; secondᴸ)
open import CA13I.Replay using (Trace ; made ; spare ; traced ; replay ; replayed ; each-of)

first-number second-number : Nat → Tree Nat
first-number  n = observeNat (firstᴸ (program independent n []))
second-number n = observeNat (secondᴸ (program independent n []))

below : Nat → Nat → Tree (Nat × Nat)
below n a = second-number n >>=ᵀ λ b → ret (a , b)

-- The generated tree, for every bound
split-tree : (n : Nat) → tree independent n ≡ (first-number n >>=ᵀ below n)
split-tree n = refl

-- The callers: what each answer of the first number has decided, in the order of the search.
-- The search of the pair is the search of the second tree once for each of them.
occurrences : Nat → Nat → List (Trace Nat)
occurrences n f = answers (traced f [] (first-number n))

callers : Nat → List Decisions
callers n = each-of made (occurrences n n)

searched-again : (n f : Nat) → search f [] (tree independent n) ≡ replay [] (below n) (traced f [] (first-number n))
searched-again n f = replayed f (first-number n) (below n) []

-- What each of them has left of one common limit. A record has ONE limit in its type.
left-over : Nat → Nat → List Nat
left-over n f = each-of spare (occurrences n f)

------------------------------------------------------------------------
-- The generated `triangle` has the repeat too: its second number is a draw up to the FIRST one.
-- But that tree reads the keys that its callers have decided, and no two of them decided alike.

same-first same-second : Nat → Tree Nat
same-first  n = observeNat (firstᴸ (program full n []))
same-second n = observeNat (secondᴸ (program full n []))

split-triangle : (n : Nat) → tree full n ≡ (same-first n >>=ᵀ λ a → same-second n >>=ᵀ λ b → ret (a , b))
split-triangle n = refl

triangle-callers : Nat → List Decisions
triangle-callers n = each-of made (answers (traced n [] (same-first n)))
