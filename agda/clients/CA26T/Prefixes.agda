{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T, the part that runs, for one block of a plan. `f` units of fuel pay for the first
-- f open keys, one prefix for each choice of their bits. All prefixes decide the same keys, so
-- each one that is possible has equally many solutions, 2 to a number that is read once off the
-- store of the block. So whole prefixes are skipped by subtraction. No proof is here.
module CA26T.Prefixes where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import Kics.Runtime using (ID ; Decisions ; decided)
open import CA13H.Language using (Val)
import CA13H.Language as S
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; select)
open import CA15A.Solve using (store)
open import CA15A.Translate using (age)
open import CA15D.Rows using (Row)
open import CA18D.Word using (shut)
open import CA19B.Told using (told ; solved)
open import CA21E.Fates using (two^)
open import CA21J.Tuples using (Selection)
open import CA22I.Bounds using (feasible)
open import CA24K.Classes using (older ; mentions ; as-row)
open import CA24K.Image using (nought)

private variable
  A P : Set

------------------------------------------------------------------------
-- 1. The decisions after f units, `false` first

paid  : (n : Nat) → Nat → Decisions → Keys n → List Decisions
paidC : Maybe Bool → (n : Nat) → Nat → Decisions → ID → Keys n → List Decisions
paid zero    f δ _        = δ ∷ []
paid (suc n) f δ (i , is) = paidC (decided i δ) n f δ i is
paidC (just _) n f       δ i is = paid n f δ is
paidC nothing  n zero    δ i is = δ ∷ []
paidC nothing  n (suc f) δ i is = paid n f ((i , false) ∷ δ) is ++ paid n f ((i , true) ∷ δ) is

-- One of them. Only its keys are used below, and those are the same for all.
one-paid  : (n : Nat) → Nat → Decisions → Keys n → Decisions
one-paidC : Maybe Bool → (n : Nat) → Nat → Decisions → ID → Keys n → Decisions
one-paid zero    f δ _        = δ
one-paid (suc n) f δ (i , is) = one-paidC (decided i δ) n f δ i is
one-paidC (just _) n f       δ i is = one-paid n f δ is
one-paidC nothing  n zero    δ i is = δ
one-paidC nothing  n (suc f) δ i is = one-paid n f ((i , false) ∷ δ) is

------------------------------------------------------------------------
-- 2. The positions with a decided key, as a selection of names

marks : (n : Nat) → Decisions → Keys n → Bits n
marks zero    δ _        = tt
marks (suc n) δ (i , is) = shut δ i , marks n δ is

if-one : Bool → Nat → Nat
if-one true  k = suc k
if-one false k = k

ones : (n : Nat) → Bits n → Nat
ones zero    _       = 0
ones (suc n) (b , f) = if-one b (ones n f)

add-name : {m j : Nat} (b : Bool) → S.Var m → Selection m j → Selection m (if-one b j)
add-name true  x s = s , x
add-name false x s = s

-- `at` finds a position of the rest in the whole row.
names : (n : Nat) {m : Nat} → (Var n → Var m) → (f : Bits n) → Selection m (ones n f)
names zero        at _       = tt
names (suc n) {m} at (b , f) = add-name b (age m (at (inl tt))) (names n (λ x → at (inr x)) f)

------------------------------------------------------------------------
-- 3. How many free names of the store no row of a selection depends on

unless-seen : Bool → Nat → Nat
unless-seen true  c = c
unless-seen false c = suc c

hidden : (w j : Nat) → Store w → Row w j → Nat
hidden zero    j σ             r = zero
hidden (suc w) j (σ , just h)  r = hidden w j σ (older w j h r)
hidden (suc w) j (σ , nothing) r = unless-seen (mentions w j r) (hidden w j σ (older w j nought r))

module _ (n : Nat) (ks : Keys n) (gs : Guards n) where

  left-open : Bits n → Maybe (Store n) → Nat
  left-open f nothing  = 0
  left-open f (just σ) = hidden n (ones n f) σ (as-row n _ (names n (λ x → x) f))

  -- 2 to this number solutions for each possible prefix. One solver start, no row.
  open-after : Nat → Decisions → Nat
  open-after f δ = left-open (marks n (one-paid n f δ ks) ks) (store n (told n [] ks ++ gs))

  possible : Nat → Decisions → List Decisions
  possible f δ = select (feasible n ks gs) (paid n f δ ks)

------------------------------------------------------------------------
-- 4. Selection: if all prefixes of a list have n rows, the one with the k-th row is found by
-- subtraction.

prefix-of  : Nat → List P → Nat → Maybe (P × Nat)
prefix-ofC : Bool → Nat → P → List P → Nat → Maybe (P × Nat)
prefix-of n []       k = nothing
prefix-of n (p ∷ ps) k = prefix-ofC (k < n) n p ps k
prefix-ofC true  n p ps k = just (p , k)
prefix-ofC false n p ps k = prefix-of n ps (k - n)

in-it : Maybe (P × Nat) → (P → Nat → Maybe A) → Maybe A
in-it nothing        h = nothing
in-it (just (p , k)) h = h p k

-- The k-th assignment, if each solution stands for w of them: its solution, and its number
-- among those of the solution. Only the rows of one prefix are made.
module _ (n : Nat) (ks : Keys n) (gs : Guards n) where

  selected : (w f : Nat) → Decisions → Nat → Maybe (Bits n × Nat)
  selected w f δ k = in-it (prefix-of (two^ (open-after n ks gs f δ) * w) (possible n ks gs f δ) k) λ ε r → prefix-of w (solved n ε ks gs) r
