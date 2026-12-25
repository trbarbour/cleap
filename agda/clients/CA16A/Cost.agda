{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16A: how much of the compressed store the right sides hold that wait. Where each name is the beginning of the
-- next one, an update makes every node of its result anew, so two states share nothing. At the first answer of
-- `climb n`, n right sides wait, and their states have 0, 1, ..., n - 1 nodes: n(n - 1)/2 together.
--
-- `waits` is a model of what the search holds there. That the compiled program holds it is observed, by a census of the
-- heap in agda/ca16a/waiting.py, and not proved.
module CA16A.Cost where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Examples using (Natᴸ)
open import Link.Read using (observe)
open import Meaning.Demand using (nat)
open import Search.Programs using (numᴸ)
open import CA10C.Polynomials using (+-suc; +-assoc; +-comm; +-zero)
open import CA10D.Workloads using (length)
open import CA11C.Compressed
open import CA11C.Size using (nodes)
open import CA16A.Programs

------------------------------------------------------------------------
-- Names, each the beginning of the next one

-- How the next name goes on: one bit and whatever follows it.
More : Set
More = Bool × ID

name : ID → List More → ID
name w []             = w
name w ((b , u) ∷ es) = w ++ b ∷ name u es

_then_ : List More → More → List More
[]       then e = e ∷ []
(d ∷ es) then e = d ∷ (es then e)

-- The store after a decision `v` at the names of `[]`, of the first extension, and so on: a path without a branch.
spine : ID → Bool → List More → Trie Bool
spine w v []             = node w (just v) leaf leaf
spine w v ((b , u) ∷ es) = one-side w v b (spine u v es)

-- A label meets a name that goes on after it.
longer : (w : ID) (b : Bool) (i : ID) → meet w (w ++ b ∷ i) ≡ beyond b i
longer []          b i = refl
longer (false ∷ w) b i = longer w b i
longer (true ∷ w)  b i = longer w b i

------------------------------------------------------------------------
-- One update

-- How many nodes `put` makes, case by case as it is defined. CA11C.Count has the same numbers beside others, for its
-- measured program, and so it isn't of the core.
makes  : {V : Set} → ID → Trie V → Nat
makesM : {V : Set} → Meet → Trie V → Trie V → Nat
makes i leaf           = 1
makes i (node w _ l r) = makesM (meet w i) l r
makesM same             l r = 1
makesM (beyond false j) l r = suc (makes j l)
makesM (beyond true j)  l r = suc (makes j r)
makesM (inside _ _)     l r = 2
makesM (apart _ _ _)    l r = 3

next-is-new : (w : ID) (v : Bool) (es : List More) (e : More) → at (spine w v es) (name w (es then e)) ≡ nothing
next-is-new w v [] (b , u) rewrite longer w b u with b
... | false = refl
... | true  = refl
next-is-new w v ((false , u) ∷ es) e rewrite longer w false (name u (es then e)) = next-is-new u v es e
next-is-new w v ((true  , u) ∷ es) e rewrite longer w true  (name u (es then e)) = next-is-new u v es e

put-next : (w : ID) (v : Bool) (es : List More) (e : More) → put (name w (es then e)) v (spine w v es) ≡ spine w v (es then e)
put-next w v [] (b , u) rewrite longer w b u with b
... | false = refl
... | true  = refl
put-next w v ((false , u) ∷ es) e rewrite longer w false (name u (es then e)) = cong (λ t → node w (just v) t leaf) (put-next u v es e)
put-next w v ((true  , u) ∷ es) e rewrite longer w true  (name u (es then e)) = cong (λ t → node w (just v) leaf t) (put-next u v es e)

spine-nodes : (w : ID) (v : Bool) (es : List More) → nodes (spine w v es) ≡ suc (length es)
spine-nodes w v []                 = refl
spine-nodes w v ((false , u) ∷ es) = cong suc (trans (+-zero _) (spine-nodes u v es))
spine-nodes w v ((true  , u) ∷ es) = cong suc (spine-nodes u v es)

made-next : (w : ID) (v : Bool) (es : List More) (e : More) → makes (name w (es then e)) (spine w v es) ≡ suc (length (es then e))
made-next w v [] (b , u) rewrite longer w b u with b
... | false = refl
... | true  = refl
made-next w v ((false , u) ∷ es) e rewrite longer w false (name u (es then e)) = cong suc (made-next u v es e)
made-next w v ((true  , u) ∷ es) e rewrite longer w true  (name u (es then e)) = cong suc (made-next u v es e)

-- NOTHING IS SHARED: the update makes as many nodes as its result has.
all-new : (w : ID) (v : Bool) (es : List More) (e : More)
        → makes (name w (es then e)) (spine w v es) ≡ nodes (put (name w (es then e)) v (spine w v es))
all-new w v es e = trans (made-next w v es e) (trans (sym (spine-nodes w v (es then e))) (cong nodes (sym (put-next w v es e))))

------------------------------------------------------------------------
-- The right sides that wait when the search reaches the leaf that is leftmost under its decisions, outermost first.
-- Each holds the state of its parent, since its own update is made when it is entered.

waits  : {A : Set} → Nat → Trie Bool → Tree A → List (Trie Bool)
waitsC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → List (Trie Bool)
waits n τ (ret _)        = []
waits n τ fail           = []
waits n τ (choice i l r) = waitsC (at τ i) n τ i l r
waitsC (just false) n       τ i l r = waits n τ l
waitsC (just true)  n       τ i l r = waits n τ r
waitsC nothing      zero    τ i l r = []
waitsC nothing      (suc n) τ i l r = τ ∷ waits n (put i false τ) l

total : List (Trie Bool) → Nat
total []       = 0
total (τ ∷ τs) = nodes τ + total τs

------------------------------------------------------------------------
-- `climb`, for every n

private
  ff : More
  ff = false , false ∷ []

  repeated : Nat → List More
  repeated zero    = []
  repeated (suc d) = ff ∷ repeated d

  repeated-then : (d : Nat) → repeated d then ff ≡ repeated (suc d)
  repeated-then zero    = refl
  repeated-then (suc d) = cong (ff ∷_) (repeated-then d)

  repeated-length : (d : Nat) → length (repeated d) ≡ d
  repeated-length zero    = refl
  repeated-length (suc d) = cong suc (repeated-length d)

  -- The name of the choice at depth d, and the store when the search is there.
  way : Nat → ID
  way d = name (false ∷ []) (repeated d)

  state : Nat → Trie Bool
  state zero    = leaf
  state (suc d) = spine (false ∷ []) false (repeated d)

  open-here : (d : Nat) → at (state d) (way d) ≡ nothing
  open-here zero    = refl
  open-here (suc d) = trans (cong (λ es → at (state (suc d)) (name _ es)) (sym (repeated-then d))) (next-is-new _ false (repeated d) ff)

  go-on : (d : Nat) → put (way d) false (state d) ≡ state (suc d)
  go-on zero    = refl
  go-on (suc d) = trans (cong (λ es → put (name _ es) false (state (suc d))) (sym (repeated-then d)))
                        (trans (put-next _ false (repeated d) ff) (cong (spine _ false) (repeated-then d)))

  state-nodes : (d : Nat) → nodes (state d) ≡ d
  state-nodes zero    = refl
  state-nodes (suc d) = trans (spine-nodes _ false (repeated d)) (cong suc (repeated-length d))

  -- d + (d + 1) + ... , n numbers
  sum-from : Nat → Nat → Nat
  sum-from d zero    = 0
  sum-from d (suc n) = d + sum-from (suc d) n

  descend : (n d : Nat) → total (waits n (state d) (observe nat (climbᴸ (way d) (numᴸ n)))) ≡ sum-from d n
  descend zero    d = refl
  descend (suc n) d rewrite open-here d | go-on d =
    trans (cong (_+ total (waits n (state (suc d)) (observe nat (climbᴸ (way (suc d)) (numᴸ n))))) (state-nodes d)) (cong (d +_) (descend n (suc d)))

  sum-end : (d n : Nat) → sum-from d (suc n) ≡ sum-from d n + (d + n)
  sum-end d zero    = refl
  sum-end d (suc n) = trans (cong (d +_) (trans (sum-end (suc d) n) (cong (sum-from (suc d) n +_) (sym (+-suc d n)))))
                            (sym (+-assoc d (sum-from (suc d) n) (d + suc n)))

-- 0 + 1 + ... + (n - 1)
below : Nat → Nat
below zero    = 0
below (suc n) = below n + n

-- THE COST, for every n: the nodes of all states that wait at the first answer.
climb-holds : (n : Nat) → total (waits n leaf (climbing n)) ≡ below n
climb-holds n = trans (descend n 0) (sums n)
  where
  sums : (n : Nat) → sum-from 0 n ≡ below n
  sums zero    = refl
  sums (suc n) = trans (sum-end 0 n) (cong (_+ n) (sums n))

_ : below 1000 ≡ 499500
_ = refl

-- `upTo` finds its first answer on the left of the first choice, and there one right side waits, with an empty state.
_ : total (waits 9 leaf (observe nat (Kics.Examples.upToᴸ (left []) (numᴸ 9)))) ≡ 0
_ = refl
