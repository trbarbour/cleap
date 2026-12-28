{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32F, closed cases with numbers written by hand, and two wrong ways to sweep.
module CA32F.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA27F.Controls using (two-of)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (three ; x-true ; by-table)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30F.Controls using (one-row ; every)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (unasked)
open import CA31F.Controls using (a ; b ; c ; not-x ; chain ; disjoint ; x-not-h ; number-of ; cell-of)
open import CA31F.Sweep using (Rule ; no-sweep ; near-sweep ; near ; tries ; module Swept)
open import CA31R.Tight using (three-first ; bounds)
open import CA32F.Sweeping

private variable
  j n : Nat

numbers-of : Family (Block j) n → Family Nat n
numbers-of = each tuples

-- After the parts: the best limits, and how many solves are left. In `run` the checkpoints are between the rounds.
run-with : Maybe Nat → Rule → List Nat → Family (Block j) n → Limits × Nat
run-with period rule parts as = by (S.add-all parts (S.start , 0))
  where
  module S = Sweeping joint tuples as (numbers-of as) rule three-first period
  by : S.Account → Limits × Nat
  by (c , left) = S.best c , left

run : Rule → List Nat → Family (Block j) n → Limits × Nat
run = run-with nothing

-- The ledger after these questions, each with its sweep
after : Rule → Family (Block j) n → List (Question n) → Ledger n
after rule as = from (fresh (numbers-of as))
  where
  from : Ledger _ → List (Question _) → Ledger _
  from t []       = t
  from t (q ∷ qs) = from (Swept.answered joint tuples as (numbers-of as) rule t q) qs

------------------------------------------------------------------------
-- 1. Two images that share nothing. With the sweep two solves give the number, however they are
-- divided, and the third is given back. Without it all three are paid.

two-images : Family (Block 2) 3
two-images = three x-true not-x x-true

divided : (run near-sweep (3 ∷ []) two-images ≡ (from-to 4 4 , 1)) × ((run near-sweep (1 ∷ 1 ∷ 1 ∷ []) two-images ≡ (from-to 4 4 , 1)) × ((run near-sweep (0 ∷ 2 ∷ 1 ∷ []) two-images ≡ (from-to 4 4 , 1))
        × ((run no-sweep (3 ∷ []) two-images ≡ (from-to 4 4 , 0)) × (by-table two-images ≡ 4))))
divided = refl , refl , refl , refl , refl

-- The zero that is passed on: one row lies in x, and x shares nothing with not x. So the third
-- pair is not worth a solve any more. Without the sweep it is.
zero-passed-on : let qs = pair a b ∷ pair b c ∷ [] in
                 (cell-of (after near-sweep disjoint qs) a c ≡ (0 , 0)) × ((unasked (numbers-of disjoint) (after near-sweep disjoint qs) (pair a c) ≡ false)
               × ((unasked (numbers-of disjoint) (after no-sweep disjoint qs) (pair a c) ≡ true) × (number-of disjoint a c ≡ 0)))
zero-passed-on = refl , refl , refl , refl

-- The same for a number: one row, x and all rows.
number-passed-on : let qs = pair a b ∷ pair b c ∷ [] in
                   (unasked (numbers-of chain) (after near-sweep chain qs) (pair a c) ≡ false) × (unasked (numbers-of chain) (after no-sweep chain qs) (pair a c) ≡ true)
number-passed-on = refl , refl

-- A solved triple stays as it is when later pairs are swept.
triple-stays : let qs = triple a b c ∷ pair a b ∷ pair b c ∷ [] in
               (thirds (look (after near-sweep chain qs) b c) ≡ (a , 1) ∷ []) × (unasked (numbers-of chain) (after near-sweep chain qs) (triple a b c) ≡ false)
triple-stays = refl , refl

-- A sweep can cost a solve. Four blocks over three bits, with a look after each solve: without the
-- sweep five solves give the number 7, and with it six do. The sweep answers a question, so the
-- client comes to the next one, and that one tells less.
costly : Family (Block 3) 4
costly = (((tt , says (n₀ is true ∷ n₂ ≐ n₀ ∷ [])) , says (n₁ is true ∷ [])) , says (n₁ is false ∷ n₂ ≢ n₀ ∷ [])) , says (n₀ is true ∷ [])
  where
  n₀ n₁ n₂ : Var 3
  n₀ = inl tt
  n₁ = inr (inl tt)
  n₂ = inr (inr (inl tt))
  says : Problem 3 → Block 3
  says = block 3 (((tt , n₂) , n₁) , n₀)

costs-one : (run-with (just 0) no-sweep (5 ∷ []) costly ≡ (from-to 7 7 , 0)) × ((run-with (just 0) near-sweep (5 ∷ []) costly ≡ (from-to 6 7 , 0)) × (run-with (just 0) near-sweep (6 ∷ []) costly ≡ (from-to 7 7 , 0)))
costs-one = refl , refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose: the sweep passes on triples too. One row lies in x, and shares nothing with
-- x-not-h. So the triple of the row and the two others is 0, and that of x and the two others is 1.
-- Copied to x, the 0 is too low, and the upper limit is below the number.

small-in-large : Family (Block 2) 3
small-in-large = three x-true x-not-h x-not-h

all-pairs : List (Question 3)
all-pairs = pair a b ∷ pair a c ∷ pair b c ∷ []

copied : (bounds (numbers-of small-in-large) (triple-solved (after near-sweep small-in-large all-pairs) b c a (tuples (joint (joint one-row x-not-h) x-not-h))) ≡ from-to 2 1)
       × ((bounds (numbers-of small-in-large) (after near-sweep small-in-large (triple a b c ∷ all-pairs)) ≡ from-to 2 2) × (by-table small-in-large ≡ 2))
copied = refl , refl , refl

------------------------------------------------------------------------
-- 3. Wrong on purpose: a sweep where a part ends, and not after each solve. Then it matters how
-- the solves are divided. The pairs are in a fixed order, and one that is known costs nothing.

module AtPartEnds (as : Family (Block j) n) where

  -- With so many solves: the ledger, the pairs to come, and the solves that are paid
  part : Nat → List (Var n × Var n) → Ledger n → Nat → Ledger n × (List (Var n × Var n) × Nat)
  part _       []             t paid = t , [] , paid
  part zero    es             t paid = t , es , paid
  part (suc k) ((u , v) ∷ es) t paid = by (unasked (numbers-of as) t (pair u v))
    where
    by : Bool → Ledger n × (List (Var n × Var n) × Nat)
    by true  = part k es (pair-solved t u v (number-of as u v)) (suc paid)
    by false = part (suc k) es t paid

  paid : List Nat → List (Var n × Var n) → Nat
  paid parts es = from parts es (fresh (numbers-of as)) 0
    where
    swept-all : List (Var n × Var n) → Ledger n → Ledger n
    swept-all []             t = t
    swept-all ((u , v) ∷ es) t = swept-all es (tries (numbers-of as) (near u v) t)

    from : List Nat → List (Var n × Var n) → Ledger n → Nat → Nat
    from []       _  t m = m
    from (p ∷ ps) es t m = next (part p es t m)
      where
      next : Ledger n × (List (Var n × Var n) × Nat) → Nat
      next (t , es′ , m) = from ps es′ (swept-all es t) m

part-ends-matter : let es = (a , c) ∷ (b , c) ∷ (a , b) ∷ [] in (AtPartEnds.paid two-images (2 ∷ 1 ∷ []) es ≡ 2) × (AtPartEnds.paid two-images (3 ∷ []) es ≡ 3)
part-ends-matter = refl , refl
