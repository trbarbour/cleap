{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24R, the part that runs: CA23F's bounds and CA22I's side by side, what each of them
-- asks the solver, and the two better numbers together. CA23F asks once for a stopped block.
-- CA22I asks once for each paid prefix of it. No proof is here.
module CA24R.Both where

open import Kics.Base
open import Kics.Runtime using (Decisions ; decided ; ID)
open import CA14C.Program using (Keys ; Guards ; program)
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Plan using (Plan ; block ; split)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends)
open import CA20D.Account using (account ; left-to-pay)
open import CA22I.Bounds using (checked-interval ; feasible)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most ; asked) renaming (interval to by-block-pair)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The two intervals

as-bounds : Nat × Nat → Bounds
as-bounds (a , b) = a to b

by-block by-prefix together : (m : Nat) → Keys m → Nat → Decisions → Plan A → Bounds
by-block  m ws f δ p = by-block-pair m ws f δ p
by-prefix m ws f δ p = as-bounds (checked-interval m ws f δ p)
-- The lower number of the one and the upper number of the other
together  m ws f δ p = least (by-block m ws f δ p) to most (by-prefix m ws f δ p)

------------------------------------------------------------------------
-- 2. Starts of the solver, and rows that are asked of it: one for each start that has any

record Work : Set where
  constructor _starts_rows
  field
    starts forced : Nat
open Work public

nothing-done : Work
nothing-done = 0 starts 0 rows

infixr 5 _and-then_
_and-then_ : Work → Work → Work
(a starts b rows) and-then (c starts d rows) = (a + c) starts (b + d) rows

question : Bool → Work
question true  = 1 starts 1 rows
question false = 1 starts 0 rows

if-stopped : Maybe Nat → Work → Work
if-stopped nothing  w = nothing-done
if-stopped (just _) w = w

-- Only halted ends are asked for.
at-ends : (Decisions → Bool) → Decisions → List (End A) → Work
at-ends φ δ []                  = nothing-done
at-ends φ δ ((r , halted) ∷ es) = question (φ (follow δ r)) and-then at-ends φ δ es
at-ends φ δ ((r , _) ∷ es)      = at-ends φ δ es

block-work prefix-work : Nat → Decisions → (n : Nat) → Keys n → Guards n → Work
block-work  f δ n ks gs = if-stopped (left-to-pay (need n δ ks) f) (question (feasible n ks gs δ))
prefix-work f δ n ks gs = at-ends (feasible n ks gs) δ (ends f δ (program n ks gs λ _ → tt))

along  : ((n : Nat) → Nat → Decisions → Keys n → Guards n → Work) → Nat → Decisions → Plan A → Work
alongC : ((n : Nat) → Nat → Decisions → Keys n → Guards n → Work) → Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → Work
along w f δ (block n ks gs g) = w n f δ ks gs
along w f δ (split i p q)     = alongC w (decided i δ) f δ i p q
alongC w (just false) f       δ i p q = along w f δ p
alongC w (just true)  f       δ i p q = along w f δ q
alongC w nothing      zero    δ i p q = nothing-done
alongC w nothing      (suc f) δ i p q = along w f ((i , false) ∷ δ) p and-then along w f ((i , true) ∷ δ) q

work-by-block work-by-prefix : Nat → Decisions → Plan A → Work
work-by-block  = along λ n f δ ks gs → block-work f δ n ks gs
work-by-prefix = along λ n f δ ks gs → prefix-work f δ n ks gs
