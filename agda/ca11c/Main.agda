{-# OPTIONS --cubical-compatible #-}

-- Step CA11C, the isolated driver, with its only postulate: input and output. A request
-- is `<store><join><member><demand> <k> <n> <fuel>`:
--
--   store   l the runtime's list   t CA10D's trie   c compressed paths
--   join    s strict (the runtime's)   w waiting (CA10C's)
--   member  u upTo k   t CA10F's triangle k   c calls k n   p pairs k n   (all generated; u and t ignore n)
--           o CA11C.Workloads.own k n   f far k n                         (written by hand)
--           m n searches one after another of upTo k, each with other answers: b + x for b = n .. 1. Only with v
--   demand  r every answer   v every number (status, count, sum)   1 the first answer alone   c CA11C.Count's counts
--
-- No proof is imported.
module Main where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; showOutcome; _&_)
import CA10F.Workload as W
open import CA10F.Program using (totals; showStatus)
open import CA10J.Searches using (Store; list; trie; Join; strict; waiting; searchBy)
open import CA11C.Compressed using (searchᶜ; waitingᶜ)
open import CA11C.Count using (counted; costs; work)
open import CA11C.Deep using (calls-tree; pairs-tree)
open import CA11C.Workloads using (own; far)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.IO
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Work : Set where
  constructor on
  field
    ty   : Ty
    tree : Tree (Val ty)

works : Char → Nat → Nat → Maybe Work
works 'u' k n = just (on _ (W.tree W.chain k))
works 't' k n = just (on _ (W.tree W.full k))
works 'c' k n = just (on nat (calls-tree k n))
works 'p' k n = just (on nat (pairs-tree k n))
works 'o' k n = just (on nat (own k n))
works 'f' k n = just (on nat (far k n))
works _   k n = nothing

data Engine : Set where
  old        : Store → Join → Engine
  compressed : Join → Engine

engine : Char → Char → Maybe Engine
engine 'l' 's' = just (old list strict)
engine 'l' 'w' = just (old list waiting)
engine 't' 's' = just (old trie strict)
engine 't' 'w' = just (old trie waiting)
engine 'c' 's' = just (compressed strict)
engine 'c' 'w' = just (compressed waiting)
engine _   _   = nothing

by : {A : Set} → Engine → Nat → Tree A → Outcome A
by (old s j)            n t = searchBy s j n t
by (compressed strict)  n t = searchᶜ n t
by (compressed waiting) n t = waitingᶜ n t

-- One tree is shared by all, so what is repeated is the search. Its answers depend on b,
-- so no search can stand for another.
many : Engine → Nat → Tree Nat → Nat → Status → Nat → Nat → String
many e fuel t zero    s count sum = showStatus s & " " & primShowNat count & " " & primShowNat sum & "\n"
many e fuel t (suc b) s count sum with by e fuel (mapᵀ (suc b +_) t)
... | r with totals nat (answers r) count sum
...   | count′ , sum′ = many e fuel t b (both (status r) s) count′ sum′

infixl 5 _&&&_
_&&&_ : String → Nat → String
s &&& n = s & " " & primShowNat n

show : (τ : Ty) → Char → Engine → Tree (Val τ) → Nat → String
show τ 'r' e t fuel = showOutcome τ (by e fuel t)
show τ 'v' e t fuel with by e fuel t
... | r with totals τ (answers r) 0 0
...   | count , sum = showStatus (status r) & " " & primShowNat count & " " & primShowNat sum & "\n"
show τ '1' e t fuel with answers (by e fuel t)
... | []    = "none\n"
... | v ∷ _ = showValue τ v & "\n"
show τ 'c' e t fuel with counted fuel t
... | costs a b c d f (work g h i j) = (primShowNat a &&& b &&& c &&& d &&& f &&& g &&& h &&& i &&& j) & "\n"
show τ _   e t fuel = "not a request\n"

numbers : List Char → Maybe (Nat × (Nat × Nat))
numbers cs with number cs
... | nothing            = nothing
... | just (k , ' ' ∷ ds) with number ds
...   | nothing            = nothing
...   | just (n , ' ' ∷ es) with last es
...     | just fuel = just (k , n , fuel)
...     | nothing   = nothing
numbers cs | just (k , ' ' ∷ ds) | just (n , _) = nothing
numbers cs | just (k , _) = nothing

respond : Maybe Engine → Char → Char → Maybe (Nat × (Nat × Nat)) → String
respond (just e) 'm' 'v' (just (k , n , fuel)) = many e fuel (W.tree W.chain k) n exhausted 0 0
respond (just e) m d (just (k , n , fuel)) with works m k n
... | just (on τ t) = show τ d e t fuel
... | nothing       = "not a request\n"
respond _ _ _ _ = "not a request\n"

program : String → String
program input with primStringToList input
... | s ∷ j ∷ m ∷ d ∷ ' ' ∷ cs = respond (engine s j) m d (numbers cs)
... | _                        = "not a request\n"

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
