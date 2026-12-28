{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32I, closed cases with texts and replies written by hand: a plan and its numbers, a place that
-- goes on, a changed plan with the same first row, texts that were cut off or changed, and a
-- place that is accepted although nobody read so far.
module CA32I.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; mapMaybe)
open import CA14C.Program using (var ; _≐_)
open import CA22B.Text using (Symbol ; end ; d0 ; d1 ; read ; write)
open import CA23G.Cursor using (ask)
open import CA29C.Controls using (one ; two)
open import CA30I.Reader using (shown ; after)
open import CA31I.Exact using (state-at)
open import CA31I.Place using (Slip ; slip ; admit ; back)
open import CA32I.Codec
open import CA32I.Saved

------------------------------------------------------------------------
-- 1. One plan: on the left two free bits, on the right they are equal. Its answers are both bits, and on the right the first one alone.

fork : Code
fork = split one (block 2 (two , one , tt) [] (var (inl tt) ∷ var (inr (inl tt)) ∷ []))
                 (block 2 (two , one , tt) (var (inl tt) ≐ var (inr (inl tt)) ∷ []) (var (inl tt) ∷ []))

-- Size 3, a split at `one`. On the left 2 names, no guard and two terms; on the right 2 names, one guard and one term.
-- A name has its length in front, and a position x is 2 + x.
fork-numbers : List Nat
fork-numbers = 3 ∷ 1 ∷ 1 ∷ 1 ∷ (0 ∷ 2 ∷ 2 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 2 ∷ 3 ∷ (0 ∷ 2 ∷ 2 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 3 ∷ 1 ∷ 2 ∷ []))

fork-right : put code fork [] ≡ fork-numbers
fork-right = refl

-- Version 1, the plan, fuel 5, no first decision, one choice (`one` is 0), and the row 1 0 with its last bit in front
after-one : List Nat
after-one = 1 ∷ (fork-numbers ++ 5 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ [])

text-after : (c : Code) (f : Nat) (δ : Decisions) → Nat → Maybe (List Symbol)
text-after c f δ q = mapMaybe (store c f δ) (state-at f δ (meaning c) q)

texts : (text-after fork 5 [] 1 ≡ just (write after-one)) × (text-after fork 5 [] 3 ≡ nothing)
texts = refl , refl

------------------------------------------------------------------------
-- 2. Going on from a text

rest : (c : Code) (f : Nat) (δ : Decisions) → List Nat → Refusal ⊎ List (List Bool)
rest c f δ ns = by (restore c f δ (write ns))
  where
  by : Refusal ⊎ Here c f δ → Refusal ⊎ List (List Bool)
  by (inl r) = inl r
  by (inr s) = inr (ask (shown f) (after f) 9 (just s))

goes-on : rest fork 5 [] after-one ≡ inr ((true ∷ false ∷ []) ∷ (true ∷ []) ∷ [])
goes-on = refl

-- One digit fewer, one number fewer, and one more
damaged : (decode (write after-one) ≡ just (saved 1 fork (slip 5 [] ((one , false) ∷ []) (false ∷ true ∷ []))))
        × ((decode (d1 ∷ end ∷ []) ≡ nothing) × ((decode (write (after-one ++ 0 ∷ [])) ≡ nothing) × (rest fork 5 [] (1 ∷ fork-numbers) ≡ inl malformed)))
damaged = refl , (refl , (refl , refl))

-- The digit 0 in front of a number is refused, though the numbers are the same.
spelled-otherwise : (read (d0 ∷ write after-one) ≡ after-one) × (decode (d0 ∷ write after-one) ≡ nothing)
spelled-otherwise = refl , refl

------------------------------------------------------------------------
-- 3. A changed plan with the same first row. CA31I's slip has no plan, and so it is accepted there, and other answers follow.

free tied : Code
free = block 2 (two , one , tt) [] (var (inl tt) ∷ var (inr (inl tt)) ∷ [])
tied = block 2 (two , one , tt) (var (inl tt) ≐ var (inr (inl tt)) ∷ []) (var (inl tt) ∷ var (inr (inl tt)) ∷ [])

first-row : List Nat → Slip → List Nat
first-row ns z = 1 ∷ (ns ++ put slips z [])

at-first : Slip
at-first = slip 5 [] [] (false ∷ false ∷ [])

from-slip : (c : Code) → Slip → List (List Bool)
from-slip c z = by (admit 5 [] (meaning c) z)
  where
  by : Maybe _ → List (List Bool)
  by nothing  = []
  by (just x) = ask (shown 5) (after 5) 9 (back 5 [] (meaning c) x)

same-first-row : (text-after free 5 [] 0 ≡ just (write (first-row (put code free []) at-first))) × (text-after tied 5 [] 0 ≡ just (write (first-row (put code tied []) at-first)))
same-first-row = refl , refl

unseen : (from-slip free at-first ≡ (false ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) × (from-slip tied at-first ≡ (false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])
unseen = refl , refl

seen : (rest tied 5 [] (first-row (put code free []) at-first) ≡ inl other-plan) × (rest tied 5 [] (first-row (put code tied []) at-first) ≡ inr ((false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []))
seen = refl , refl

-- The rows are the same everywhere, and only what is shown of them has changed.
shows-less : Code
shows-less = block 2 (two , one , tt) [] (var (inl tt) ∷ [])

shown-otherwise : rest shows-less 5 [] (first-row (put code free []) at-first) ≡ inl other-plan
shown-otherwise = refl

-- Other fuel, another first decision, another version, a row that isn't there. The request is `tied`.
others : (rest tied 4 [] (first-row (put code tied []) at-first) ≡ inl other-run) × ((rest tied 5 ((two , true) ∷ []) (first-row (put code tied []) at-first) ≡ inl other-run)
       × ((rest tied 5 [] (2 ∷ (put code tied [] ++ put slips at-first [])) ≡ inl other-version) × (rest tied 5 [] (first-row (put code tied []) (slip 5 [] [] (false ∷ true ∷ []))) ≡ inl no-such-place)))
others = refl , (refl , (refl , refl))

-- A position outside of the row is no term, so a stored plan can't name one.
no-position : (get (term 2) (3 ∷ []) ≡ just (var (inr (inl tt)) , [])) × (get (term 2) (4 ∷ []) ≡ nothing)
no-position = refl , refl

------------------------------------------------------------------------
-- 4. No proof of what was read. Somebody has read nothing, and writes the last row by hand. It is accepted: the reader comes by there after
-- three answers. The three answers before are not told to anybody.

last-slip : Slip
last-slip = slip 5 [] [] (true ∷ true ∷ [])

by-hand : List Nat
by-hand = first-row (put code free []) last-slip

accepted-anyway : (text-after free 5 [] 3 ≡ just (write by-hand)) × (rest free 5 [] by-hand ≡ inr ((true ∷ true ∷ []) ∷ []))
accepted-anyway = refl , refl
