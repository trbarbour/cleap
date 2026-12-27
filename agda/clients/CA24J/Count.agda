{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24J, the part that runs: two bounds on how many assignments win in the end, read off
-- CA20D's account. For a stopped block the store is asked whether a row can fail one of the
-- guards. If none can, all assignments that agree with the block's decisions win, and the block
-- counts exactly, however much of it is paid. No row of it is listed. No proof is here.
module CA24J.Count where

open import Kics.Base
open import Kics.Runtime using (Decisions ; decided ; ID)
open import CA14C.Program using (Keys ; Guards ; Atom ; _≐_ ; _≠_ ; program)
open import CA18D.Word using (need)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20D.Account
open import CA22I.Bounds using (two^ ; some ; feasible) renaming (interval to by-ends)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The question to the store

-- The guard that holds of exactly the rows that fail `g`
opposite : {n : Nat} → Atom n → Atom n
opposite (s ≐ t) = s ≠ t
opposite (s ≠ t) = s ≐ t

-- Does a row fail the guard? It agrees with the decisions, and with itself at repeated keys.
-- One such row is enough, and the list is lazy.
can-fail : (n : Nat) → Decisions → Keys n → Atom n → Bool
can-fail n δ ks g = some (solved n δ ks (opposite g ∷ []))

unless : Bool → Bool → Bool
unless true  b = false
unless false b = b

-- One question for each guard, up to the first that a row can fail
free : (n : Nat) → Decisions → Keys n → Guards n → Bool
free n δ ks []       = true
free n δ ks (g ∷ gs) = unless (can-fail n δ ks g) (free n δ ks gs)

data Verdict : Set where
  every-row no-row unknown : Verdict

judge : Bool → Bool → Verdict
judge true  _     = every-row
judge false true  = unknown
judge false false = no-row

-- What isn't free gets CA22I's question: does any row pass? It is asked only then.
verdict : (n : Nat) → Decisions → Keys n → Guards n → Verdict
verdict n δ ks gs = judge (free n δ ks gs) (feasible n ks gs δ)

------------------------------------------------------------------------
-- 2. The bounds of one waiting item, and of a list of them

record Bounds : Set where
  constructor _to_
  field
    least most : Nat
open Bounds public
infix 5 _to_

infixr 6 _⊕_
_⊕_ : Bounds → Bounds → Bounds
(a to b) ⊕ (c to d) = (a + c) to (b + d)

exactly : Nat → Bounds
exactly k = k to k

-- `w` is the number of assignments that the item stands for (CA22D).
judged : Verdict → Nat → Bounds
judged every-row w = exactly w
judged no-row    w = exactly 0
judged unknown   w = 0 to w

if-paid : Maybe Nat → Nat → Nat
if-paid nothing  k = k
if-paid (just _) k = 0

module _ (m : Nat) (ws : Keys m) where

  stands : Decisions → Nat
  stands δ = two^ (need m δ ws)

  -- A stopped split isn't looked into.
  of-work : Decisions → Work A → Bounds
  of-work δ (unsplit i p q)    = judged unknown (stands δ)
  of-work δ (part n ks gs g _) = judged (verdict n δ ks gs) (stands δ)

  of-held : Held A → Bounds
  of-held h = of-work (decisions h) (work h)

  still-open : List (Held A) → Bounds
  still-open []       = exactly 0
  still-open (h ∷ hs) = of-held h ⊕ still-open hs

------------------------------------------------------------------------
-- 3. The finished blocks. Their winners are counted by the ends that the search has reached.

  finished  : Nat → Decisions → Plan A → Nat
  finishedC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → Nat
  finished f δ (block n ks gs g) = if-paid (left-to-pay (need n δ ks) f) (fst (by-ends m ws f δ (program n ks gs g)))
  finished f δ (split i p q)     = finishedC (decided i δ) f δ i p q
  finishedC (just false) f       δ i p q = finished f δ p
  finishedC (just true)  f       δ i p q = finished f δ q
  finishedC nothing      zero    δ i p q = 0
  finishedC nothing      (suc f) δ i p q = finished f ((i , false) ∷ δ) p + finished f ((i , true) ∷ δ) q

  -- The account is CA20D's own and isn't changed, so its status isn't either.
  interval : Nat → Decisions → Plan A → Bounds
  interval f δ p = exactly (finished f δ p) ⊕ still-open (waiting (account f δ [] p))
