{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24S, closed runs of `Kics.Runtime.search` with numbers written by hand, all pairs of
-- clauses against the listed completions, and wrong ways to group. The search and the names are
-- CA23I's: the caller sees x and z, the private bits are y and w.
module CA24S.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (answers)
open import CA13H.Language using (Val ; Var ; Problem ; _is_)
open import CA13H.Brute using (same)
open import CA15B.Program using (Partial)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA19D.Spec using (Branch ; branch ; Tagged ; skip)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; _is_or_is_ ; own-is ; if-own ; common ; if-common)
open import CA23I.Cases using (Mixed ; mixed ; base ; clauses ; Found* ; Search* ; as-case ; mixed-of ; runtime*) renaming (cases to cases-before)
open import CA23I.Controls using (key ; x ; z ; xz-are ; chosen ; two* ; cut-left ; shared ; fixed ; apart-bits ; one-bit ; three
  ; x-or-y ; z-or-not-y ; x-or-not-y ; not-x-or-y ; not-x-or-not-y ; listed)
open import CA23I.Exact using (rows*)
open import CA24S.Groups hiding (listed)

at-fuel : Nat → Problem 2 → Search* 3 2 → Nat
at-fuel f cs t = counted-now 3 2 key f cs t

Four : Set
Four = Nat × Nat × Nat × Nat

-- The numbers for x, z = 00, 01, 10, 11, and all together
table : Mixed 5 → Four × Nat
table l = (now (xz-are false false) , now (xz-are false true) , now (xz-are true false) , now (xz-are true true)) , now []
  where
  now : Problem 2 → Nat
  now cs = at-fuel 1 cs (chosen l)

-- How many cases, here and in CA23I
case-numbers : Mixed 5 → Nat × Nat
case-numbers l = size (groups l) , size (cases-before (base l) (clauses l))

------------------------------------------------------------------------
-- 1. One name in several clauses. y and w are private.

y-is w-is : Bool → Bool → Clause 2 5
y-is a b = x is a or inl tt is b
w-is a b = x is a or inr (inl tt) is b

two-bits : List (Clause 2 5) → Mixed 5
two-bits cs = mixed (branch 2 []) cs

-- `(x or y) and (x or w)`: if x is false both are asked for, once each.
same-literal : (table (two-bits (y-is true true ∷ w-is true true ∷ [])) ≡ ((1 , 1 , 4 , 4) , 10)) × (case-numbers (two-bits (y-is true true ∷ w-is true true ∷ [])) ≡ (2 , 4))
same-literal = refl , refl

-- Opposite literals of one name are one cut, too: each side asks for one bit.
opposite : (table (two-bits (y-is true true ∷ w-is false true ∷ [])) ≡ ((2 , 2 , 2 , 2) , 8)) × (case-numbers (two-bits (y-is true true ∷ w-is false true ∷ [])) ≡ (2 , 4))
opposite = refl , refl

-- `(x or y) and (x or not y)` is x: the demands contradict each other where x is false.
contradiction : (table (one-bit (x-or-y ∷ x-or-not-y ∷ [])) ≡ ((0 , 0 , 2 , 2) , 4)) × (case-numbers (one-bit (x-or-y ∷ x-or-not-y ∷ [])) ≡ (2 , 4))
contradiction = refl , refl

many : List (Clause 2 5)
many = y-is true true ∷ w-is true false ∷ y-is false false ∷ w-is false true ∷ y-is true true ∷ w-is false true ∷ []

many-clauses : (table (two-bits many) ≡ ((1 , 1 , 1 , 1) , 4)) × (case-numbers (two-bits many) ≡ (2 , 64))
many-clauses = refl , refl

------------------------------------------------------------------------
-- 2. Two names with one private bit: nothing to group, and the demands still meet.

shared-bit : (table shared ≡ ((0 , 1 , 1 , 2) , 4)) × (case-numbers shared ≡ (4 , 4))
shared-bit = refl , refl

two-names : (table (one-bit three) ≡ ((0 , 0 , 1 , 2) , 3)) × (case-numbers (one-bit three) ≡ (4 , 8))
two-names = refl , refl

different-bits : table apart-bits ≡ ((1 , 2 , 2 , 4) , 9)
different-bits = refl

no-clauses : (table (one-bit []) ≡ ((2 , 2 , 2 , 2) , 8)) × (case-numbers (one-bit []) ≡ (1 , 1))
no-clauses = refl , refl

------------------------------------------------------------------------
-- 3. Bits that were fixed before: y, or the common x

preset-own : (table (fixed true) ≡ ((0 , 1 , 0 , 1) , 2)) × (table (fixed false) ≡ ((0 , 0 , 1 , 1) , 2))
preset-own = refl , refl

x-given : Bool → Mixed 5
x-given b = mixed (branch 1 (skip 1 x is b ∷ [])) (x-or-y ∷ x-or-y ∷ not-x-or-not-y ∷ [])

preset-common : (table (x-given true) ≡ ((0 , 0 , 1 , 1) , 2)) × (table (x-given false) ≡ ((1 , 1 , 0 , 0) , 2))
preset-common = refl , refl

------------------------------------------------------------------------
-- 4. Tags and a cut, as in CA23I

numbers : Nat → Problem 2 → Search* 3 2 → List Nat
numbers f cs t = go (by-tag 3 2 cs (answers (runtime* 3 2 key f t)))
  where
  go : List (Partial 3 × Nat) → List Nat
  go []             = []
  go ((_ , c) ∷ cs) = c ∷ go cs

by-fuel : (numbers 0 [] cut-left ≡ []) × (numbers 1 [] cut-left ≡ 8 ∷ []) × (numbers 2 [] cut-left ≡ 1 ∷ 3 ∷ 8 ∷ [])
by-fuel = refl , refl , refl

------------------------------------------------------------------------
-- 5. All lists of at most two clauses on x or z with y or w: 273 of them, against the listed
-- completions, which know no case.

private
  bits : List Bool
  bits = false ∷ true ∷ []

  all-clauses : List (Clause 2 5)
  all-clauses = each (x ∷ z ∷ []) λ c → each bits λ a → each (inl tt ∷ inr (inl tt) ∷ []) λ o → map (λ b → c is a or o is b) bits

  lists : List (List (Clause 2 5))
  lists = [] ∷ map (_∷ []) all-clauses ++ each all-clauses λ c → map (λ d → c ∷ d ∷ []) all-clauses

  equal : Nat → Nat → Bool
  equal zero    zero    = true
  equal (suc a) (suc b) = equal a b
  equal _       _       = false

  differences : List Bool
  differences = each lists λ cs → keep (equal (at-fuel 1 [] (chosen (two-bits cs))) (listed 1 [] (chosen (two-bits cs))))
    where
    keep : Bool → List Bool
    keep true  = []
    keep false = false ∷ []

small-lists : size lists ≡ 273
small-lists = refl

all-small : differences ≡ []
all-small = refl

------------------------------------------------------------------------
-- 6. Wrong accounts

count-with : (Mixed 5 → List (Branch 5)) → Problem 2 → Mixed 5 → Nat
count-with parts cs l = total (λ a → total (λ b → completions-of 3 2 cs (as-case a b)) (parts l)) (answers (runtime* 3 2 key 1 (chosen l)))

-- The signs are forgotten: on both sides every clause of the name asks for its private bit.
unsigned : Mixed 5 → List (Branch 5)
unsigned (mixed (branch m ds) cs) = map (branch m) (go (names cs) ds)
  where
  asks : Var 5 → List (Clause m 5) → Problem (m + 5)
  asks v []       = []
  asks v (c ∷ cs) = if-asked (same-name v (common c)) false (own-is c (if-own c)) (asks v cs)
  go : List (Var 5) → Problem (m + 5) → List (Problem (m + 5))
  go []       ds = ds ∷ []
  go (v ∷ vs) ds = go vs (skip m v is true ∷ (asks v cs ++ ds)) ++ go vs (skip m v is false ∷ (asks v cs ++ ds))

Signs-free : Set
Signs-free = (l : Mixed 5) → count-with unsigned [] l ≡ at-fuel 1 [] (chosen l)
not-signs-free : Signs-free → ⊥
not-signs-free h with h (one-bit (x-or-y ∷ []))
... | ()

-- If both signs ask for the same private literal, nothing is noticed.
unnoticed : count-with unsigned [] (one-bit (x-or-y ∷ not-x-or-y ∷ [])) ≡ at-fuel 1 [] (chosen (one-bit (x-or-y ∷ not-x-or-y ∷ [])))
unnoticed = refl

-- The rows case by case, and the rows in the order of the specification: as many, not the same list
found : Mixed 5 → List (Found* 3 2)
found l = answers (runtime* 3 2 key 1 (chosen l))

in-order by-case : Mixed 5 → List (Tagged 3 2)
in-order l = each (found l) λ a → rows* 3 2 [] a
by-case l = each (found l) λ a → each (groups (mixed-of a)) λ b → rows* 3 2 [] (fst a , (fst (snd a) , mixed b []))

as-many : size (by-case (one-bit (x-or-y ∷ []))) ≡ size (in-order (one-bit (x-or-y ∷ [])))
as-many = refl

Same-list : Set
Same-list = (l : Mixed 5) → by-case l ≡ in-order l
not-same-list : Same-list → ⊥
not-same-list h with h (one-bit (x-or-y ∷ []))
... | ()
