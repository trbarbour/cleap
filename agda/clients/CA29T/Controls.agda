{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T, closed cases, computed by Agda. Each says what the bill is, and the least fuel
-- with which an ordinary search ends.
module CA29T.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Search.Programs using (numᴸ)
open import CA19F.Package using (tree)
open import CA19F.Queries using (wider-offer)
open import CA27O.Controls using (four)
open import CA28C.Price using (ladder)
open import CA29T.Draws using (plan-apart)
open import CA29T.Exact using (Reaches)
open import CA29T.Price

-- The least fuel up to the first number with which the search ends
least : {A : Set} → (limit m : Nat) → Decisions → Tree A → Nat
least zero        m δ T = m
least (suc limit) m δ T = by (status (search m δ T))
  where
  by : Status → Nat
  by exhausted = m
  by cut       = least limit (suc m) δ T

-- The bill, the least fuel, and the count of open keys
seen : (List Nat → Bool) → Decisions → Rows → Nat × Nat × Nat
seen go δ rows = bill δ rows , least 9 0 δ (drawn go (λ vs → vs) rows []) , counted δ rows

-- Three draws, with 2, 1 and 2 places
rows : Rows
rows = plan (2 ∷ 1 ∷ 2 ∷ []) []

x₀ x₁ y₀ z₀ z₁ : ID
x₀ = left []
x₁ = left (right x₀)
y₀ = left (right [])
z₀ = left (right (right []))
z₁ = left (right z₀)

their-keys : rows ≡ (x₀ ∷ x₁ ∷ []) ∷ (y₀ ∷ []) ∷ (z₀ ∷ z₁ ∷ []) ∷ []
their-keys = refl

------------------------------------------------------------------------
-- 1. Every draw is finished, and the bill is exact.

nothing-decided : seen always [] rows ≡ (5 , 5 , 5)
nothing-decided = refl

-- An early value of the first draw: its second key can't be reached any more.
value-selected : seen always ((x₀ , false) ∷ []) rows ≡ (3 , 3 , 4)
value-selected = refl

-- A decision to go on is one less to pay, and hides nothing.
went-on : seen always ((x₀ , true) ∷ []) rows ≡ (4 , 4 , 4)
went-on = refl

-- Both, in different draws, in both orders
in-two-draws : (seen always ((z₀ , false) ∷ (x₀ , true) ∷ []) rows ≡ (2 , 2 , 3)) × (seen always ((x₀ , true) ∷ (z₀ , false) ∷ []) rows ≡ (2 , 2 , 3))
in-two-draws = refl , refl

-- No draw, and draws without a choice
no-draw : (seen always [] [] ≡ (0 , 0 , 0)) × (seen always [] (plan (0 ∷ 0 ∷ []) []) ≡ (0 , 0 , 0))
no-draw = refl , refl

------------------------------------------------------------------------
-- 2. A draw that nobody reads. `wider t u b c` draws x, w and y and doesn't use w. The bill of
-- x and y is the least fuel of the whole query. With w it would be too high.

x-row w-row y-row : List ID
x-row = ladder 2 (left (left []))
w-row = ladder 2 (left (left (right [])))
y-row = ladder 1 (left (left (right (right []))))

query : Decisions → Nat × Nat × Nat
query δ = bill δ (x-row ∷ y-row ∷ []) , bill δ (x-row ∷ w-row ∷ y-row ∷ []) , least 9 0 δ (tree wider-offer [] (four 2 2 2 1))

unused-draw : (query [] ≡ (3 , 5 , 3)) × (query ((left (left []) , false) ∷ []) ≡ (1 , 3 , 1))
unused-draw = refl , refl

------------------------------------------------------------------------
-- 3. Two draws with a key in common: the second pays nothing for it. So the bill is too high.

twice : Rows
twice = (x₀ ∷ x₁ ∷ []) ∷ (x₀ ∷ x₁ ∷ []) ∷ []

shared-key : seen always [] twice ≡ (4 , 2 , 4)
shared-key = refl

-- After a decision the two may also agree: here nothing that is open is asked for twice.
shared-but-hidden : seen always ((x₀ , false) ∷ []) twice ≡ (0 , 0 , 2)
shared-but-hidden = refl

------------------------------------------------------------------------
-- 4. A guard. With `not-zero` a path stops when a draw ends with 0, and these are the longest
-- ones. With `only-zero` it stops with every other value, and the longest path goes on.

not-zero only-zero : List Nat → Bool
not-zero (0 ∷ _) = false
not-zero _       = true
only-zero (0 ∷ _) = true
only-zero (_ ∷ _) = false
only-zero []      = true

two : Rows
two = plan (1 ∷ 3 ∷ []) []

stopped : (seen always [] two ≡ (4 , 4 , 4)) × (seen only-zero [] two ≡ (4 , 4 , 4)) × (seen not-zero [] (plan (2 ∷ 1 ∷ []) []) ≡ (3 , 3 , 3))
stopped = refl , refl , refl

-- The last key of a draw offers a value too, and the path to that value is as long. So
-- `not-zero` alone doesn't break the rule. A guard that wants the first value does.
largest-first : List Nat → Bool
largest-first (2 ∷ []) = true
largest-first (_ ∷ []) = false
largest-first _        = true

guard-breaks : seen largest-first [] (plan (2 ∷ 1 ∷ []) []) ≡ (3 , 2 , 3)
guard-breaks = refl

-- After the first value is selected, the same guard stops nothing.
guard-passes : seen largest-first ((x₀ , false) ∷ []) (plan (2 ∷ 1 ∷ []) []) ≡ (1 , 1 , 2)
guard-passes = refl

-- The premise of the theorem, with the value 2 of the first draw and 0 of the second
its-premise : Reaches largest-first (λ vs → vs) ((x₀ , false) ∷ []) (plan (2 ∷ 1 ∷ []) []) []
its-premise = 2 , refl , inr (refl , 0 , inl refl , inl refl)
