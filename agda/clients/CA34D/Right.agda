{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D, the theorems. Take any four members that show finitely many things each, for example four of
-- CA27F's blocks, and let c be CA33E's fourteen numbers of them.
--
-- * A number u is attainable if four finite sets with the same fourteen numbers have a union of u elements.
-- * Each number in the interval for all four gives an attainable number (`each-attained`). The sets are
--   computed. And there are no others (`attained-inside`).
-- * CA31R's client never excludes an attainable number, whatever its rounds, checkpoints and parts are, and
--   whatever it has solved (`never-excluded`). Nor do CA31D's limits after any list of pair and triple
--   questions, with any plan (`not-by-questions`).
-- * No rule that reads the fourteen numbers only, and is right for finite sets, is better than the interval
--   (`no-better-rule`).
--
-- The sets need not be blocks.
module CA34D.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-zero ; +-suc)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30E.Plan using (Plan)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31D.Two using (two-limits)
open import CA31R.Right using (module Around)
open import CA31R.Tight using (Step ; module Opened)
open import CA32P.Escape using (all-four ; p₁ ; p₂ ; p₃ ; p₄)
open import CA32P.Right using (module Finish)
open import CA33E.Interval
open import CA33E.Right using (module Interval)
open import CA33E.Tight
open import CA34D.Finite renaming (number to size-of ; number-right to size-right)
open import CA34D.Same
open import CA34D.Sets using (four-sets ; sets-numbers ; sets-all)

private
  taken-back : (u m k : Nat) → u + m ≡ k → u ≡ (k - m)
  taken-back u m k e = subst (λ v → u ≡ (v - m)) e (sym (off u m))
    where
    off : (u m : Nat) → ((u + m) - m) ≡ u
    off u zero    = +-zero u
    off u (suc m) = trans (cong (_- suc m) (+-suc u m)) (off u m)

  -- The single members' numbers are four of the fourteen.
  singles-of : Proper → Family Nat 4
  singles-of c = (((tt , Proper.w c) , Proper.x c) , Proper.y c) , Proper.z c

Inside : Limits → Nat → Set
Inside k u = (lowest k ≤ u) × (u ≤ highest k)

------------------------------------------------------------------------
-- 1. Four finite sets, and the numbers that a union can have

module OfSets {n : Nat} where
  open Determined (element-discrete n) Has elements shared shared-exact size-of size-right public
  open Interval (element-discrete n) Has elements shared shared-exact size-of size-right public using (union-inside)
  open Pairs (element-discrete n) Has elements shared shared-exact size-of size-right public using (Some ; union)
  open Around (element-discrete n) Has elements shared shared-exact size-of size-right public using (around)
  open Two (element-discrete n) Has elements shared shared-exact size-of size-right public using (after-questions ; all-solved)
  open Finish (element-discrete n) Has elements shared shared-exact size-of size-right public using (all-numbers)

record Attainable (c : Proper) (u : Nat) : Set where
  field
    tags         : Nat
    sets         : Family (Sizes tags) 4
    same-numbers : OfSets.numbers-of sets ≡ c
  -- Each element of the union once
  members : List (Element tags)
  members = fst (OfSets.union sets)
  field
    in-union     : size members ≡ u

-- Regions give four sets with their numbers, and the union is what the last region says.
from-regions : (r : Regions) → Attainable (counted r) (union-with (counted r) (Regions.all r))
from-regions r = record { tags = 15 ; sets = ys ; same-numbers = sets-numbers r
  ; in-union = trans (taken-back _ _ _ (OfSets.all-numbers ys (fst U) (snd U))) (trans (cong (λ q → union-with (OfSets.numbers-of ys) q) (sets-all r)) (cong (λ c → union-with c (Regions.all r)) (sets-numbers r))) }
  where
  ys = four-sets r
  U = OfSets.union ys

attained-inside : (c : Proper) (u : Nat) → Attainable c u → Inside (union-limits c) u
attained-inside c u a = subst (λ c → Inside (union-limits c) u) same-numbers (subst (Inside (union-limits (OfSets.numbers-of sets))) in-union (OfSets.union-inside sets members (snd (OfSets.union sets))))
  where open Attainable a

------------------------------------------------------------------------
-- 2. Any four members

module Against {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) (xs : Family X 4) where

  open Determined d Shows listed meet meet-exact number number-right using (numbers-of ; answer-is)
  open Interval d Shows listed meet meet-exact number number-right using (fitting)
  open Two d Shows listed meet meet-exact number number-right using (all-solved)

  C : Proper
  C = numbers-of xs

  private
    N = each number xs

    fits : Fits C (all-four meet number xs)
    fits = fitting (at xs p₁) (at xs p₂) (at xs p₃) (at xs p₄)

  -- Each number in the interval is that of four sets.
  each-attained : (q : Nat) → Between C q → Attainable C (union-with C q)
  each-attained q b = subst (λ c → Attainable c (union-with c q)) (attained C q (between-fits C (all-four meet number xs) q fits b)) (from-regions (regions C q))

  module _ (u : Nat) (a : Attainable C u) where
    open Attainable a
    private
      M = each size-of sets

      M-is : M ≡ N
      M-is = cong singles-of same-numbers

      pairs : (i j : Var 4) → number (meet (at xs i) (at xs j)) ≡ size-of (shared (at sets i) (at sets j))
      pairs i j = trans (answer-is xs (pair i j)) (trans (cong (λ c → answer-from c (pair i j)) (sym same-numbers)) (sym (OfSets.answer-is sets (pair i j))))

      triples : (i j k : Var 4) → number (meet (meet (at xs i) (at xs j)) (at xs k)) ≡ size-of (shared (shared (at sets i) (at sets j)) (at sets k))
      triples i j k = trans (answer-is xs (triple i j k)) (trans (cong (λ c → answer-from c (triple i j k)) (sym same-numbers)) (sym (OfSets.answer-is sets (triple i j k))))

    -- CA31R's client, after any parts
    never-excluded : (steps : List Step) (period : Maybe Nat) (parts : List Nat) → Inside (Opened.after-parts meet number steps period parts xs) u
    never-excluded steps period parts = subst (λ k → Inside k u) (sym (same-limits meet number xs shared size-of sets N pairs triples steps period parts refl M-is))
      (subst (Inside (Opened.after-parts shared size-of steps period parts sets)) in-union (OfSets.around sets members (snd (OfSets.union sets)) steps period parts))

    -- CA31D's limits after any questions about pairs and triples
    not-by-questions : (qs : List (Question 4)) (P : Plan 0 4) → Inside (two-limits N (all-solved xs qs (fresh N)) P) u
    not-by-questions qs P = subst (λ k → Inside k u) (trans (cong (λ t → two-limits M t P) (sym (same qs (fresh M)))) (trans (cong (λ ns → two-limits ns (ledger ns qs (fresh ns)) P) M-is) (cong (λ t → two-limits N t P) (own qs (fresh N)))))
      (subst (Inside (two-limits M (OfSets.all-solved sets qs (fresh M)) P)) in-union (OfSets.after-questions sets qs P members (snd (OfSets.union sets))))
      where
      ledger : Family Nat 4 → List (Question 4) → Ledger 4 → Ledger 4
      ledger ns []       t = t
      ledger ns (q ∷ qs) t = ledger ns qs (Solve.solved meet number xs ns t q)
      own : (qs : List (Question 4)) (t : Ledger 4) → ledger N qs t ≡ all-solved xs qs t
      own []       t = refl
      own (q ∷ qs) t = own qs (Solve.solved meet number xs N t q)
      same : (qs : List (Question 4)) (t : Ledger 4) → ledger M qs t ≡ OfSets.all-solved sets qs t
      same []       t = refl
      same (q ∷ qs) t = trans (cong (ledger M qs) (same-solved meet number xs shared size-of sets M pairs triples t q)) (same qs (Solve.solved shared size-of sets M t q))

  -- So its limits always contain the whole interval for the union.
  private
    union-ends : (q : Nat) → Between C q → (steps : List Step) (period : Maybe Nat) (parts : List Nat) → Inside (Opened.after-parts meet number steps period parts xs) (union-with C q)
    union-ends q b = never-excluded (union-with C q) (each-attained q b)

    some : Between C (all-four meet number xs)
    some = fits-between C (all-four meet number xs) fits

    not-empty : lowest (four-limits C) ≤ highest (four-limits C)
    not-empty = ≤-trans (lowest (four-limits C)) (all-four meet number xs) (highest (four-limits C)) (fst some) (snd some)

  never-narrower : (steps : List Step) (period : Maybe Nat) (parts : List Nat) → let k = Opened.after-parts meet number steps period parts xs in
                   (lowest k ≤ lowest (union-limits C)) × (highest (union-limits C) ≤ highest k)
  never-narrower steps period parts = fst (union-ends (highest (four-limits C)) (not-empty , ≤-refl (highest (four-limits C))) steps period parts)
                                    , snd (union-ends (lowest (four-limits C)) (≤-refl (lowest (four-limits C)) , not-empty) steps period parts)

  -- A rule that is right for finite sets has the interval's numbers within its limits.
  no-better-rule : (rule : Proper → Limits) → ((c : Proper) (u : Nat) → Attainable c u → Inside (rule c) u) → (q : Nat) → Between C q → Inside (rule C) (union-with C q)
  no-better-rule rule right q b = right C (union-with C q) (each-attained q b)

------------------------------------------------------------------------
-- 3. CA27F's blocks

module OfBlocks {j : Nat} = Against (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
