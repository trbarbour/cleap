{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22I, the part that runs: two numbers between which the final number of successful
-- rows lies, read off the ends of a search that fuel has stopped. An end stands for 2 to the
-- number of requested keys that its path left open. A stopped end can still win all of its
-- rows, unless it stopped in a block whose guards can't hold any more. No proof is here.
module CA22I.Bounds where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Guards ; program ; map)
open import CA18D.Word using (need)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; block ; split)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; step ; ends)

private variable
  A : Set

two^ : Nat → Nat
two^ zero    = 1
two^ (suc k) = two^ k * 2

weight : (m : Nat) → Keys m → Decisions → End A → Nat
weight m ws δ (r , _) = two^ (need m (follow δ r) ws)

------------------------------------------------------------------------
-- Ends with a mark. `false` says that no row of the end can win.

Marked : Set → Set
Marked A = Bool × End A

if-true : Bool → Nat → Nat
if-true true  n = n
if-true false n = 0

-- What an end is sure to win, and what it can still win
sure : Kind A → Nat → Nat
sure (won _) n = n
sure lost    n = 0
sure halted  n = 0

possible : Bool → Kind A → Nat → Nat
possible b (won _) n = n
possible b lost    n = 0
possible b halted  n = if-true b n

least most : (m : Nat) → Keys m → Decisions → List (Marked A) → Nat
least m ws δ []             = 0
least m ws δ ((_ , e) ∷ es) = sure (snd e) (weight m ws δ e) + least m ws δ es
most  m ws δ []             = 0
most  m ws δ ((b , e) ∷ es) = possible b (snd e) (weight m ws δ e) + most m ws δ es

-- The list is an argument, so that compiled code makes it once for the two numbers.
bounds : (m : Nat) → Keys m → Decisions → List (Marked A) → Nat × Nat
bounds m ws δ es = least m ws δ es , most m ws δ es

------------------------------------------------------------------------
-- 1. Any tree: every stopped end can win.

plain : List (End A) → List (Marked A)
plain = map (true ,_)

interval : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat × Nat
interval m ws f δ t = bounds m ws δ (plain (ends f δ t))

------------------------------------------------------------------------
-- 2. A plan: if fuel stops a path in a block, the solver is asked for a row of the block that
-- agrees with what the path drew and passes the guards. One is enough, and the list is lazy.

some : List A → Bool
some []      = false
some (_ ∷ _) = true

feasible : (n : Nat) → Keys n → Guards n → Decisions → Bool
feasible n ks gs δ = some (solved n δ ks gs)

marked : (Decisions → Bool) → Decisions → List (End A) → List (Marked A)
marked φ δ = map λ e → φ (follow δ (fst e)) , e

later : ID → Bool → Marked A → Marked A
later i b (φ , e) = φ , step i b e

checked  : Nat → Decisions → Plan A → List (Marked A)
checkedC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → List (Marked A)
checked f δ (block n ks gs g) = marked (feasible n ks gs) δ (ends f δ (program n ks gs g))
checked f δ (split i p q)     = checkedC (decided i δ) f δ i p q
checkedC (just false) f       δ i p q = checked f δ p
checkedC (just true)  f       δ i p q = checked f δ q
checkedC nothing      zero    δ i p q = (true , [] , halted) ∷ []
checkedC nothing      (suc f) δ i p q = map (later i false) (checked f ((i , false) ∷ δ) p) ++ map (later i true) (checked f ((i , true) ∷ δ) q)

checked-interval : (m : Nat) → Keys m → Nat → Decisions → Plan A → Nat × Nat
checked-interval m ws f δ p = bounds m ws δ (checked f δ p)
