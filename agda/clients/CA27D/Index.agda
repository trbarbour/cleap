{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27D, the part that runs. One pass over a block's positions keeps an index from keys to
-- terms: a decided key has its bit, and an open one the variable of its first position. Each
-- position asks the index once. If there is a term, the position gets one condition, that its bit
-- is the one of the term. If there is none, its key goes into the index. The index is CA11C's trie
-- with compressed paths, so its size doesn't depend on how large a name is as a number. There is
-- no proof here.
module CA27D.Index where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA11C.Compressed using (Trie ; leaf ; at ; put)
open import CA14C.Program using (Keys ; Bits ; Guards ; Atom ; Term ; var ; bit ; _≐_ ; Var)
open import CA15A.Solve using (by-store)

Index : Nat → Set
Index m = Trie (Term m)

-- The newest decision for a key counts, so it goes in last.
decisions : {m : Nat} → Decisions → Index m
decisions []            = leaf
decisions ((i , b) ∷ δ) = put i (bit b) (decisions δ)

-- What the position `x` with the key `i` does to the index and to the conditions, by what the index said
learn : {m : Nat} → Maybe (Term m) → ID → Var m → Index m → Index m
learn (just _) i x T = T
learn nothing  i x T = put i (var x) T

tell : {m : Nat} → Maybe (Term m) → Var m → Guards m → Guards m
tell (just t) x gs = (t ≐ var x) ∷ gs
tell nothing  x gs = gs

add : {m : Nat} → Maybe (Term m) → Var m → Guards m × Index m → Guards m × Index m
add r x (gs , T) = tell r x gs , T

-- `to` finds a position of the rest in the whole row.
pass  : {m : Nat} (n : Nat) → (Var n → Var m) → Index m → Keys n → Guards m × Index m
passC : {m : Nat} → Maybe (Term m) → (n : Nat) → (Var (suc n) → Var m) → Index m → ID → Keys n → Guards m × Index m
pass zero    to T _        = [] , T
pass (suc n) to T (i , is) = passC (at T i) n to T i is
passC r n to T i is = add r (to (inl tt)) (pass n (λ x → to (inr x)) (learn r i (to (inl tt)) T) is)

-- The conditions, and the index of the whole block, both by the one pass
built : (n : Nat) → Decisions → Keys n → Guards n × Index n
built n δ ks = pass n (λ x → x) (decisions δ) ks

indexed : (n : Nat) → Decisions → Keys n → Guards n
indexed n δ ks = fst (built n δ ks)

index : (n : Nat) → Decisions → Keys n → Index n
index n δ ks = snd (built n δ ks)

solved-by-index : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
solved-by-index n δ ks gs = by-store n (indexed n δ ks ++ gs)

------------------------------------------------------------------------
-- The two questions to an index. A decided key has no first position there: its bit is enough.

preset-of : {m : Nat} → Maybe (Term m) → Maybe Bool
preset-of (just (bit b)) = just b
preset-of _              = nothing

first-of : {m : Nat} → Maybe (Term m) → Maybe (Var m)
first-of (just (var x)) = just x
first-of _              = nothing

------------------------------------------------------------------------
-- The index after the first `k` positions

after : {m : Nat} → Nat → (n : Nat) → (Var n → Var m) → Index m → Keys n → Index m
after zero    n       to T _        = T
after (suc k) zero    to T _        = T
after (suc k) (suc n) to T (i , is) = after k n (λ x → to (inr x)) (learn (at T i) i (to (inl tt)) T) is

prefix : Nat → (n : Nat) → Decisions → Keys n → Index n
prefix k n δ ks = after k n (λ x → x) (decisions δ) ks
