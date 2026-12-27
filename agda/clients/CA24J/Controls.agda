{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24J, closed cases with results written by hand, all small blocks against a table of
-- their assignments, and wrong accounts refuted.
module CA24J.Controls where

open import Kics.Base
open import Kics.Bag using (each ; cong)
open import Kics.Runtime using (Decisions ; ret ; cut ; search ; status ; Exhausted ; exhausted)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; map ; satisfies ; select ; rows)
open import CA14C.Project using (size)
open import CA18D.Word using (consistent)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Controls using (x ; y ; z ; xyz)
open import CA20C.Ends using (ends)
open import CA20D.Account using (account ; waiting)
open import CA22I.Bounds using (feasible)
open import CA22I.Exact using (final)
open import CA24J.Count
open import CA24J.Exact using (Contains)

-- For the request x, y, z: the bounds at a fuel, and the final number
at : Nat → Decisions → Plan Nat → Bounds
at = interval 3 xyz

last : Decisions → Plan Nat → Nat
last δ p = final 3 xyz δ (tree p)

items : Nat → Decisions → Plan Nat → Nat
items f δ p = size (waiting (account f δ [] p))

first second : {n : Nat} → Term (suc (suc n))
first  = var (inl tt)
second = var (inr (inl tt))

on : Keys 2 → Guards 2 → Plan Nat
on ks gs = block 2 ks gs λ _ → 1

------------------------------------------------------------------------
-- 1. A block without a restriction, and many paid prefixes. It has five keys, and three units
-- are paid: eight ways through, one item. All 32 assignments are counted, and it still waits.

u v : _
u = true ∷ true ∷ x
v = true ∷ true ∷ y

five : Keys 5
five = x , y , z , u , v , tt

wide : Plan Nat
wide = block 5 five [] λ _ → 1

paid-prefixes : (size (ends 3 [] (tree wide)) ≡ 8) × (size (waiting (account 3 [] [] wide)) ≡ 1)
              × (interval 5 five 3 [] wide ≡ 32 to 32) × (final 5 five [] (tree wide) ≡ 32) × (status (search 3 [] (tree wide)) ≡ cut)
paid-prefixes = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Repeated draws. One key at two positions has one bit, so `first ≐ second` restricts nothing.

repeated : (at 0 [] (on (x , x , tt) (first ≐ second ∷ [])) ≡ 8 to 8) × (at 0 [] (on (x , y , tt) (first ≐ second ∷ [])) ≡ 0 to 8)
         × (at 0 [] (on (x , x , tt) (first ≠ second ∷ [])) ≡ 0 to 0)
repeated = refl , refl , refl

repeated-last : (last [] (on (x , x , tt) (first ≐ second ∷ [])) ≡ 8) × (last [] (on (x , y , tt) (first ≐ second ∷ [])) ≡ 4) × (last [] (on (x , x , tt) (first ≠ second ∷ [])) ≡ 0)
repeated-last = refl , refl , refl

------------------------------------------------------------------------
-- 3. Earlier decisions. The same guard is no restriction, a contradiction, or open.

x-true : Plan Nat
x-true = on (x , y , tt) (first ≐ bit true ∷ [])

preset : (at 0 ((x , true) ∷ []) x-true ≡ 4 to 4) × (at 0 ((x , false) ∷ []) x-true ≡ 0 to 0) × (at 0 [] x-true ≡ 0 to 8)
preset = refl , refl , refl

preset-last : (last ((x , true) ∷ []) x-true ≡ 4) × (last ((x , false) ∷ []) x-true ≡ 0) × (last [] x-true ≡ 4)
preset-last = refl , refl , refl

-- Two decisions together settle a guard between two keys.
both-given : at 0 ((x , true) ∷ (y , false) ∷ []) (on (x , z , tt) (first ≐ bit true ∷ first ≠ bit false ∷ [])) ≡ 2 to 2
both-given = refl

------------------------------------------------------------------------
-- 4. A stopped split isn't looked into, though both sides are free. One unit later they are.

both-free : Plan Nat
both-free = split z (on (x , y , tt) []) (on (x , y , tt) (second ≐ second ∷ []))

stopped-split : (at 0 [] both-free ≡ 0 to 8) × (at 1 [] both-free ≡ 8 to 8) × (last [] both-free ≡ 8) × (items 1 [] both-free ≡ 2)
stopped-split = refl , refl , refl , refl

-- Finished, free, impossible and open blocks in one plan
mixture : Plan Nat
mixture = split z (split x (block 0 tt [] λ _ → 2) (on (y , y , tt) (first ≐ second ∷ []))) (split x (on (y , y , tt) (first ≠ second ∷ [])) (on (y , y , tt) (first ≐ bit true ∷ [])))

mixture-bounds : map (λ f → at f [] mixture) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ (0 to 8) ∷ (0 to 8) ∷ (4 to 6) ∷ (5 to 5) ∷ []
mixture-bounds = refl

mixture-last : last [] mixture ≡ 5
mixture-last = refl

------------------------------------------------------------------------
-- 5. All small blocks: two positions, both kinds of key words, three sorts of decisions and at
-- most two guards. The verdict agrees with the rows, each one tested for itself.

private
  terms : List (Term 2)
  terms = bit false ∷ bit true ∷ first ∷ second ∷ []

  atoms : List (Atom 2)
  atoms = each terms λ s → each terms λ t → s ≐ t ∷ s ≠ t ∷ []

  guards : List (Guards 2)
  guards = [] ∷ map (_∷ []) atoms ++ each atoms λ g → map (λ h → g ∷ h ∷ []) atoms

  words : List (Keys 2)
  words = (x , y , tt) ∷ (x , x , tt) ∷ []

  given : List Decisions
  given = [] ∷ ((x , false) ∷ []) ∷ ((x , true) ∷ []) ∷ []

  by-rows : Nat → Nat → Verdict
  by-rows zero    _       = no-row
  by-rows (suc a) zero    = every-row
  by-rows (suc a) (suc b) = unknown

  table : Decisions → Keys 2 → Guards 2 → Verdict
  table δ ks gs = by-rows (size (select (satisfies 2 gs) fit)) (size (select (λ ρ → flip′ (satisfies 2 gs ρ)) fit))
    where
    fit : List (Bits 2)
    fit = select (consistent 2 δ ks) (rows 2)
    flip′ : Bool → Bool
    flip′ true  = false
    flip′ false = true

  agree : Verdict → Verdict → Bool
  agree every-row every-row = true
  agree no-row    no-row    = true
  agree unknown   unknown   = true
  agree _         _         = false

  differences : List Bool
  differences = each given λ δ → each words λ ks → each guards λ gs → keep (agree (verdict 2 δ ks gs) (table δ ks gs))
    where
    keep : Bool → List Bool
    keep true  = []
    keep false = false ∷ []

small-cases : size guards ≡ 1057
small-cases = refl

all-small : differences ≡ []
all-small = refl

------------------------------------------------------------------------
-- 6. Wrong accounts

-- If the two bounds meet, the search is complete.
Settles-status : Set
Settles-status = (p : Plan Nat) (f : Nat) → least (at f [] p) ≡ most (at f [] p) → Exhausted (status (search f [] (tree p)))
not-settles-status : Settles-status → ⊥
not-settles-status h = h (on (x , x , tt) (first ≐ second ∷ [])) 0 refl

-- If a row passes, all do.
Feasible-wins : Set
Feasible-wins = (gs : Guards 2) → feasible 2 (x , y , tt) gs [] ≡ true → last [] (on (x , y , tt) gs) ≡ 8
not-feasible-wins : Feasible-wins → ⊥
not-feasible-wins h with h (first ≐ bit true ∷ []) refl
... | ()

-- The earlier decisions can be left out of the question.
Forgetful : Set
Forgetful = (gs : Guards 2) → last ((x , true) ∷ []) (on (x , y , tt) gs) ≡ 4 → free 2 [] (x , y , tt) gs ≡ true
not-forgetful : Forgetful → ⊥
not-forgetful h with h (first ≐ bit true ∷ []) refl
... | ()

-- The request must name the open keys of a block, or a win may only come from the bit that an
-- unnamed key gets by convention. Then all assignments win, and the block isn't free.
unnamed : (final 1 (x , tt) [] (tree (block 1 (y , tt) (var (inl tt) ≐ bit false ∷ []) λ _ → 1)) ≡ 2) × (free 1 [] (y , tt) (var (inl tt) ≐ bit false ∷ []) ≡ false)
unnamed = refl , refl

-- And without a covering request the bounds can be wrong: each side counts all rows.
beside : Plan Nat
beside = split y (block 1 (x , tt) [] λ _ → 1) (block 1 (x , tt) [] λ _ → 2)

uncovered : (interval 1 (x , tt) 1 [] beside ≡ 4 to 4) × (final 1 (x , tt) [] (tree beside) ≡ 2)
uncovered = refl , refl
