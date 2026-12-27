{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25S, closed runs of `Kics.Runtime.search` with numbers written by hand, all pairs of
-- clauses under five conditions against the listed completions, equality chains, and wrong ways
-- to use the store. The search and the names are CA23I's: the caller sees x and z, the private
-- bits are y and w.
module CA25S.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (answers)
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Form ; Store ; solve)
open import CA15B.Program using (Partial)
open import CA15C.Finite using (size)
open import CA15D.Answer using (given-part)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA19D.Spec using (branch ; skip ; rename)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; _is_or_is_ ; common ; if-common ; own ; if-own ; own-is)
open import CA23I.Cases using (Mixed ; mixed ; Found* ; Search* ; mixed-of ; runtime*)
open import CA23I.Controls using (key ; x ; z ; xz-are ; chosen ; cut-left ; one-bit ; listed)
open import CA24S.Groups using (groups)
open import CA25S.Classes

at-fuel : Nat → Problem 2 → Search* 3 2 → Nat
at-fuel f cs t = counted-now 3 2 key f cs t

-- How many cases, here and by name
case-numbers : Problem 2 → Mixed 5 → Nat × Nat
case-numbers cs l = total (λ a → size (free-groups 3 2 cs a)) found , total (λ a → size (groups (mixed-of a))) found
  where found = answers (runtime* 3 2 key 1 (chosen l))

-- The caller's conditions on x and z
equal turned : Problem 2
equal  = inr (inl tt) ≐ inl tt ∷ []
turned = inr (inl tt) ≢ inl tt ∷ []

x-is z-is : Bool → Problem 2
x-is b = inr (inl tt) is b ∷ []
z-is b = inl tt is b ∷ []

impossible : Problem 2
impossible = equal ++ turned

------------------------------------------------------------------------
-- 1. `(x or y) and (z or w)`, and the same with one private bit

apart together : Mixed 5
apart    = mixed (branch 2 []) (x is true or inl tt is true ∷ z is true or inr (inl tt) is true ∷ [])
together = mixed (branch 1 []) (x is true or inl tt is true ∷ z is true or inl tt is true ∷ [])

-- Nothing is asked: two free bits.
open-names : (case-numbers [] apart ≡ (4 , 4)) × (at-fuel 1 [] (chosen apart) ≡ 9)
open-names = refl , refl

-- x = z is one free bit: 4 rows where it is true, and 1 where it is false.
one-class : (case-numbers equal apart ≡ (2 , 4)) × (at-fuel 1 equal (chosen apart) ≡ 5)
one-class = refl , refl

-- z is x turned round. Then one of the clauses needs its private bit.
sign : (case-numbers turned apart ≡ (2 , 4)) × (at-fuel 1 turned (chosen apart) ≡ 4) × (at-fuel 1 turned (chosen together) ≡ 2)
sign = refl , refl , refl

-- A known literal settles its clause: it holds, or the private bit is asked for.
known : (case-numbers (x-is true) apart ≡ (2 , 4)) × (at-fuel 1 (x-is true) (chosen apart) ≡ 6)
      × (case-numbers (x-is false) apart ≡ (2 , 4)) × (at-fuel 1 (x-is false) (chosen apart) ≡ 3)
      × (case-numbers (xz-are true false) apart ≡ (1 , 4)) × (at-fuel 1 (xz-are true false) (chosen apart) ≡ 2)
known = refl , refl , refl , refl , refl , refl

contradiction : (case-numbers impossible apart ≡ (0 , 4)) × (at-fuel 1 impossible (chosen apart) ≡ 0)
contradiction = refl , refl

no-clauses : (case-numbers equal (one-bit []) ≡ (1 , 1)) × (at-fuel 1 equal (chosen (one-bit [])) ≡ 4) × (case-numbers impossible (one-bit []) ≡ (0 , 1))
no-clauses = refl , refl , refl

-- The alternative itself may tie the names, also by way of a private bit.
want-w : List (Clause 2 5)
want-w = x is true or inr (inl tt) is true ∷ z is true or inr (inl tt) is true ∷ []

tied through-y : Mixed 5
tied      = mixed (branch 2 (inl tt is true ∷ skip 2 x ≐ skip 2 z ∷ [])) want-w
through-y = mixed (branch 2 (inl tt ≐ skip 2 x ∷ inl tt ≐ skip 2 z ∷ [])) want-w

by-alternative : (case-numbers [] tied ≡ (2 , 4)) × (at-fuel 1 [] (chosen tied) ≡ 3) × (case-numbers [] through-y ≡ (2 , 4))
by-alternative = refl , refl , refl

------------------------------------------------------------------------
-- 2. Tags and a cut, as in CA23I

numbers : Nat → Problem 2 → Search* 3 2 → List Nat
numbers f cs t = go (by-tag 3 2 cs (answers (runtime* 3 2 key f t)))
  where
  go : List (Partial 3 × Nat) → List Nat
  go []             = []
  go ((_ , c) ∷ cs) = c ∷ go cs

by-fuel : (numbers 0 [] cut-left ≡ []) × (numbers 1 [] cut-left ≡ 8 ∷ []) × (numbers 2 [] cut-left ≡ 1 ∷ 3 ∷ 8 ∷ []) × (numbers 2 equal cut-left ≡ 0 ∷ 2 ∷ 4 ∷ [])
by-fuel = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. An equality chain of names, each one with a clause of its own

chain : (j : Nat) → Problem j
chain zero          = []
chain (suc zero)    = []
chain (suc (suc j)) = inl tt ≐ inr (inl tt) ∷ map (rename inr) (chain (suc j))

each-name : (j : Nat) → List (Var j)
each-name zero    = []
each-name (suc j) = inl tt ∷ map inr (each-name j)

on-chain : (j : Nat) → Mixed j
on-chain j = mixed (branch 1 []) (map (λ x → x is true or inl tt is true) (each-name j))

on-class : (j : Nat) → Problem j → Maybe Nat
on-class j ds = by (solve j ds)
  where
  by : Maybe (Store j) → Maybe Nat
  by nothing  = nothing
  by (just σ) = just (size (groups (on-free σ (on-chain j))))

chains : (map (λ j → on-class j (chain j)) (1 ∷ 2 ∷ 4 ∷ 8 ∷ []) ≡ just 2 ∷ just 2 ∷ just 2 ∷ just 2 ∷ []) × (map (λ j → size (groups (on-chain j))) (1 ∷ 2 ∷ 4 ∷ 8 ∷ []) ≡ 2 ∷ 4 ∷ 16 ∷ 256 ∷ [])
chains = refl , refl

-- With one end known nothing is left to cut.
end-known : on-class 8 (inl tt is false ∷ chain 8) ≡ just 1
end-known = refl

------------------------------------------------------------------------
-- 4. All lists of at most two clauses on x or z with y or w, 273 of them, under five
-- conditions, against the listed completions, which know no case and no store

private
  bits : List Bool
  bits = false ∷ true ∷ []

  all-clauses : List (Clause 2 5)
  all-clauses = each (x ∷ z ∷ []) λ c → each bits λ a → each (inl tt ∷ inr (inl tt) ∷ []) λ o → map (λ b → c is a or o is b) bits

  lists : List (List (Clause 2 5))
  lists = [] ∷ map (_∷ []) all-clauses ++ each all-clauses λ c → map (λ d → c ∷ d ∷ []) all-clauses

  conditions : List (Problem 2)
  conditions = equal ∷ turned ∷ x-is true ∷ z-is false ∷ impossible ∷ []

  equal-numbers : Nat → Nat → Bool
  equal-numbers zero    zero    = true
  equal-numbers (suc a) (suc b) = equal-numbers a b
  equal-numbers _       _       = false

  differences : (Problem 2 → Search* 3 2 → Nat) → List (Problem 2) → List Bool
  differences count conditions = each conditions λ ds → each lists λ cs → keep (equal-numbers (count ds (chosen (mixed (branch 2 []) cs))) (listed 1 ds (chosen (mixed (branch 2 []) cs))))
    where
    keep : Bool → List Bool
    keep true  = []
    keep false = false ∷ []

all-small : (size lists ≡ 273) × (differences (at-fuel 1) conditions ≡ [])
all-small = refl , refl

------------------------------------------------------------------------
-- 5. Wrong accounts

-- The free name is taken, but not that it is turned round.
unturned : {m j : Nat} → Store j → List (Clause m j) → Parted m j
unturned σ []       = [] , []
unturned σ (c ∷ cs) = by (free-form _ σ (false , just (common c))) (unturned σ cs)
  where
  by : Form _ → Parted _ _ → Parted _ _
  by (p , nothing) r         = put-in (p , nothing) c r
  by (p , just x)  (ds , cs) = ds , (x is if-common c or own c is if-own c) ∷ cs

-- A known common literal is dropped from its clause, as if it had failed.
always-asked : {m j : Nat} → Store j → List (Clause m j) → Parted m j
always-asked σ []       = [] , []
always-asked σ (c ∷ cs) = by (free-form _ σ (false , just (common c))) (always-asked σ cs)
  where
  by : Form _ → Parted _ _ → Parted _ _
  by (p , nothing) (ds , cs) = own-is c (if-own c) ∷ ds , cs
  by (p , just x)  r         = put-in (p , just x) c r

wrongly : ({m j : Nat} → Store j → List (Clause m j) → Parted m j) → Problem 2 → Search* 3 2 → Nat
wrongly part cs t = total one (answers (runtime* 3 2 key 1 t))
  where
  one : Found* 3 2 → Nat
  one (σ , (s , mixed (branch m ds) es)) = by (solved 3 2 cs (σ , (s , mixed (branch m ds) es)))
    where
    by : Maybe (Store (m + 5)) → Nat
    by nothing  = 0
    by (just β) = let r = part (given-part m 5 β) es in total (λ b → completions-of 3 2 cs (σ , (s , b))) (groups (mixed (branch m (fst r ++ ds)) (snd r)))

sign-matters : (wrongly unturned turned (chosen together) ≡ 3) × (wrongly unturned equal (chosen together) ≡ at-fuel 1 equal (chosen together))
sign-matters = refl , refl

known-matters : (wrongly always-asked (x-is true) (chosen apart) ≡ 3) × (wrongly always-asked (x-is false) (chosen apart) ≡ at-fuel 1 (x-is false) (chosen apart))
known-matters = refl , refl

-- So the check of section 4 sees each of them.
Same-as-listed : ({m j : Nat} → Store j → List (Clause m j) → Parted m j) → Set
Same-as-listed part = (cs : Problem 2) (l : Mixed 5) → wrongly part cs (chosen l) ≡ listed 1 cs (chosen l)

not-unturned : Same-as-listed unturned → ⊥
not-unturned h with h turned together
... | ()

not-always-asked : Same-as-listed always-asked → ⊥
not-always-asked h with h (x-is true) apart
... | ()
