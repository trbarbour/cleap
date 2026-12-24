{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10D. What is measured (agda/ca10d): trees besides `upTo`, the two searches
-- behind one name, and counts of the steps that each store takes.
module CA10D.Workloads where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
open import CA10D.Trie
open import Agda.Builtin.Nat using (_*_)

data Kind : Set where
  list trie : Kind

searchWith : {A : Set} → Kind → Nat → Tree A → Outcome A
searchWith list n t = search n [] t
searchWith trie n t = searchᵗ n t

------------------------------------------------------------------------
-- Trees

-- Every path has `d` new choices, and all paths are there. The answers are numbered
-- from the left. The identity of a choice ends with the supply `s` given at the top.
bushy : Nat → Nat → Supply → Tree Nat
bushy zero    a s = ret a
bushy (suc d) a s = choice (ident s) (bushy d (a + a) (left s)) (bushy d (suc (a + a)) (right s))

-- The supply of a call that is `n` calls deep.
deep : Nat → Supply
deep zero    = []
deep (suc n) = left (right (deep n))

-- `k` new choices, then the first one again `m` times.
reread : Nat → Nat → Tree Nat
reread k m = first k (deep 0)
  where
  again : Nat → Tree Nat
  again zero    = ret 0
  again (suc m) = choice (ident (deep 0)) fail (again m)
  first : Nat → Supply → Tree Nat
  first zero    s = again m
  first (suc k) s = choice (ident s) fail (first k (left (right s)))

------------------------------------------------------------------------
-- Counts. `calls` counts the calls of `sameID`, the last one of each comparison
-- included. For a trie, `visited` counts the nodes and leaves that a lookup sees, and
-- `copied` the nodes that `put` makes: the key's length and one. These are counts of
-- the definitions above, evaluated in full. What a compiled program does is measured.

calls : ID → ID → Nat
calls (false ∷ i) (false ∷ j) = suc (calls i j)
calls (true ∷ i)  (true ∷ j)  = suc (calls i j)
calls _           _           = 1

scan : ID → Decisions → Nat × Nat              -- bindings, calls
scan i []            = 0 , 0
scan i ((j , _) ∷ δ) with sameID i j | scan i δ
... | true  | _     = 1 , calls i j
... | false | b , c = suc b , calls i j + c

visits : {V : Set} → Trie V → ID → Nat
visits leaf         _           = 1
visits (node _ _ _) []          = 1
visits (node _ l _) (false ∷ i) = suc (visits l i)
visits (node _ _ r) (true ∷ i)  = suc (visits r i)

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

record Steps : Set where
  constructor steps
  field
    lookups bindings compared visited copied : Nat

_⊕_ : Steps → Steps → Steps
steps a b c d e ⊕ steps a′ b′ c′ d′ e′ = steps (a + a′) (b + b′) (c + c′) (d + d′) (e + e′)

-- Along the search, with both states side by side.
count  : {A : Set} → Nat → Decisions → Trie Bool → Tree A → Steps
countC : {A : Set} → Maybe Bool → Nat → Decisions → Trie Bool → ID → Tree A → Tree A → Steps
count n δ t (ret _)        = steps 0 0 0 0 0
count n δ t fail           = steps 0 0 0 0 0
count n δ t (choice i l r) = steps 1 (fst (scan i δ)) (snd (scan i δ)) (visits t i) 0 ⊕ countC (decided i δ) n δ t i l r
countC (just false) n       δ t i l r = count n δ t l
countC (just true)  n       δ t i l r = count n δ t r
countC nothing      zero    δ t i l r = steps 0 0 0 0 0
countC nothing      (suc n) δ t i l r =
  steps 0 0 0 0 (suc (length i) + suc (length i))
    ⊕ (count n ((i , false) ∷ δ) (put i false t) l ⊕ count n ((i , true) ∷ δ) (put i true t) r)

-- For `upTo n` with fuel `n` the review of 24 December predicts n(n-1)/2 bindings and
-- (n³-n)/3 calls. The trie visits n² nodes and leaves, and copies 2n(n+1).
_ : count 9 [] leaf (tree (up-to 9)) ≡ steps 9 36 240 81 180
_ = refl
