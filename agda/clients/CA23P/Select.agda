{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23P, the part that runs: CA22G's selection of the k-th success and its rank, with
-- CA22H's index in place of a new count of the open keys at each path. The index says WHICH
-- keys are open and how many. The ORDER of a row's bits comes from the request: its keys are
-- walked from left to right, and a key that has got its bit is closed. The powers of two are
-- made once; a draw of an open requested key drops the first of them. No proof is here.
module CA23P.Select where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Keyed using (bit-of)
open import CA18D.Word using (presets ; aliases)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; step)
open import CA22G.Success using (Success ; top ; rest ; ladder ; more-by)
open import CA22H.Index using (Index ; count ; put ; start)
open import CA22H.Exact using (member)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The ends of the search. Each has the keys that its path left open, and their powers.

Marked : Set → Set
Marked A = End A × (Index × List Nat)

-- The powers after a draw: one less if the key was open and requested
after : Bool → List Nat → List Nat
after true  ss = rest ss
after false ss = ss

onto : ID → Bool → Marked A → Marked A
onto i b (e , m) = step i b e , m

marked  : Nat → Decisions → Index → List Nat → Tree A → List (Marked A)
markedC : Maybe Bool → Nat → Decisions → Index → List Nat → ID → Tree A → Tree A → List (Marked A)
both    : Nat → Decisions → Index → List Nat → ID → Tree A → Tree A → List (Marked A)
here    : Kind A → Index → List Nat → List (Marked A)
here e t ss = (([] , e) , (t , ss)) ∷ []
marked f δ t ss (ret v)        = here (won v) t ss
marked f δ t ss fail           = here lost t ss
marked f δ t ss (choice i l r) = markedC (decided i δ) f δ t ss i l r
markedC (just false) f       δ t ss i l r = marked f δ t ss l
markedC (just true)  f       δ t ss i l r = marked f δ t ss r
markedC nothing      zero    δ t ss i l r = here halted t ss
markedC nothing      (suc f) δ t ss i l r = both f δ (put i false t) (after (member i t) ss) i l r
both f δ t ss i l r = map (onto i false) (marked f ((i , false) ∷ δ) t ss l) ++ map (onto i true) (marked f ((i , true) ∷ δ) t ss r)

------------------------------------------------------------------------
-- 2. One row, position after position. At an open key the next digit of `k` is its bit. Any
-- other key has a bit already: from the search, or from an earlier position.

row-from  : (m : Nat) → Keys m → Index → Decisions → List Nat → Nat → Bits m
row-fromC : Bool → (m : Nat) → ID → Keys m → Index → Decisions → List Nat → Nat → Bits (suc m)
row-digit : Bool → (m : Nat) → ID → Keys m → Index → Decisions → List Nat → Nat → Bits (suc m)
row-from zero    _        t ε ss k = tt
row-from (suc m) (i , is) t ε ss k = row-fromC (member i t) m i is t ε ss k
row-fromC true  m i is t ε ss k = row-digit (k < top (rest ss)) m i is (put i false t) ε (rest ss) k
row-fromC false m i is t ε ss k = bit-of (decided i ε) , row-from m is t ε ss k
row-digit true  m i is t ε ss k = false , row-from m is t ((i , false) ∷ ε) ss k
row-digit false m i is t ε ss k = true , row-from m is t ((i , true) ∷ ε) ss (k - top ss)

-- The number of a row among those of its path, in the same way
number-from  : (m : Nat) → Keys m → Index → List Nat → Bits m → Nat
number-fromC : Bool → Bool → (m : Nat) → ID → Keys m → Index → List Nat → Bits m → Nat
number-from zero    _        t ss _       = 0
number-from (suc m) (i , is) t ss (b , ρ) = number-fromC (member i t) b m i is t ss ρ
number-fromC true  true  m i is t ss ρ = top (rest ss) + number-from m is (put i false t) (rest ss) ρ
number-fromC true  false m i is t ss ρ = number-from m is (put i false t) (rest ss) ρ
number-fromC false _     m i is t ss ρ = number-from m is t ss ρ

------------------------------------------------------------------------
-- 3. All paths, as in CA22G

pick   : (m : Nat) → Keys m → Decisions → Nat → List (Marked A) → Nat → Maybe (Success m A)
choose : Bool → (m : Nat) → Keys m → Decisions → Nat → Route → A → List (Marked A) → Index → List Nat → Nat → Maybe (Success m A)
pick m ws δ n []                                k = nothing
pick m ws δ n (((r , won v) , (t , ss)) ∷ es)   k = choose (k < top ss) m ws δ n r v es t ss k
pick m ws δ n (((r , lost) , _) ∷ es)           k = pick m ws δ n es k
pick m ws δ n (((r , halted) , _) ∷ es)         k = pick m ws δ n es k
choose true  m ws δ n r v es t ss k = just (row-from m ws t (follow δ r) ss k , r , n , v)
choose false m ws δ n r v es t ss k = pick m ws δ (suc n) es (k - top ss)

-- `a` says whether the row has one bit for each key. It is the same question on every path.
seek    : (m : Nat) → Keys m → Decisions → (a : Bool) → List (Marked A) → Bits m → Maybe Nat
seek-in : Bool → (m : Nat) → Keys m → Decisions → (a : Bool) → List (Marked A) → Index → List Nat → Bits m → Maybe Nat
seek m ws δ a []                              ρ = nothing
seek m ws δ a (((r , won _) , (t , ss)) ∷ es) ρ = seek-in (presets m (follow δ r) ws ρ && a) m ws δ a es t ss ρ
seek m ws δ a (((r , lost) , _) ∷ es)         ρ = seek m ws δ a es ρ
seek m ws δ a (((r , halted) , _) ∷ es)       ρ = seek m ws δ a es ρ
seek-in true  m ws δ a es t ss ρ = just (number-from m ws t ss ρ)
seek-in false m ws δ a es t ss ρ = more-by (top ss) (seek m ws δ a es ρ)

-- What a caller uses. The index is made once, for the request.
from-index : Nat → Decisions → Index → Tree A → List (Marked A)
from-index f δ t p = marked f δ t (ladder (count t)) p

selected : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Success m A)
selected m ws f δ p k = pick m ws δ 0 (from-index f δ (start m ws δ) p) k

ranked : (m : Nat) → Keys m → Nat → Decisions → Tree A → Bits m → Maybe Nat
ranked m ws f δ p ρ = seek m ws δ (aliases m ws ρ) (from-index f δ (start m ws δ) p) ρ
