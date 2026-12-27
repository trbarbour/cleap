{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25S, the part that runs. CA24S cuts the cases of an answer once for each common name in
-- its clauses. Here the conditions are solved first: the path's bits, what the caller sees of
-- them, the caller's own conditions and the alternative's. CA13H's store then says of each name
-- that it is known, or that it is one free bit, perhaps turned round. A clause whose common
-- literal is known is settled. The others are written on their free bits, with the sign turned
-- where the name is. Then CA24S groups them. No completion is listed, and there is no proof here.
module CA25S.Classes where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA13H.Brute using (same)
open import CA13H.Language using (Var ; Problem)
open import CA13H.Store using (Form ; Store ; top ; lower ; xor ; tell-all)
open import CA15B.Link using (Keys)
open import CA15B.Program using (Partial)
open import CA15D.Answer using (older ; given-part)
open import CA15D.Rows using (map)
open import CA18C.Regions using (region ; form ; on-top)
open import CA18C.Spec using (Shown)
open import CA18H.Lists using (total)
open import CA19D.Spec using (Branch ; branch ; locals ; says ; skip ; lifted)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; _is_or_is_ ; common ; if-common ; own ; if-own ; own-is)
open import CA23I.Cases using (Mixed ; mixed ; base ; clauses ; Found* ; Search* ; as-case ; mixed-of ; runtime*)
open import CA24S.Groups using (groups)

------------------------------------------------------------------------
-- 1. What a store says of a form in the end: a bit, or a free name, perhaps turned round

free-form : (j : Nat) → Store j → Form j → Form j
free-form zero    σ             f = f
free-form (suc j) (σ , just h)  f = older (free-form j σ (lower j h (top j f)))
free-form (suc j) (σ , nothing) f = by (top j f)
  where
  by : Bool ⊎ Form j → Form (suc j)
  by (inl p) = p , just (inl tt)
  by (inr g) = older (free-form j σ g)

------------------------------------------------------------------------
-- 2. The clauses on free names, and the private literals that are asked for in any case

Parted : Nat → Nat → Set
Parted m j = Problem (m + j) × List (Clause m j)

if-fails : {A : Set} → Bool → A → List A → List A
if-fails true  a as = as
if-fails false a as = a ∷ as

put-in : {m j : Nat} → Form j → Clause m j → Parted m j → Parted m j
put-in (p , nothing) c (ds , cs) = if-fails (same p (if-common c)) (own-is c (if-own c)) ds , cs
put-in (p , just x)  c (ds , cs) = ds , (x is xor p (if-common c) or own c is if-own c) ∷ cs

parted : {m j : Nat} → Store j → List (Clause m j) → Parted m j
parted σ []       = [] , []
parted σ (c ∷ cs) = put-in (free-form _ σ (false , just (common c))) c (parted σ cs)

on-free : {j : Nat} → Store j → Mixed j → Mixed j
on-free σ l = mixed (branch (locals (base l)) (fst s ++ says (base l))) (snd s)
  where s = parted σ (clauses l)

------------------------------------------------------------------------
-- 3. The store of one answer. What the caller sees is defined by the path's bits, so before any
-- condition is told there is nothing to solve.

upward : (k : Nat) {n : Nat} → Form n → Form (k + n)
upward zero    f = f
upward (suc k) f = older (upward k f)

seen : (n k : Nat) → Partial n → Shown n k → Store (k + n)
seen n zero    σ s       = region n σ
seen n (suc k) σ (s , f) = seen n k σ s , just (upward k (form n f))

-- The private bits are open.
opened : (m : Nat) {j : Nat} → Store j → Store (m + j)
opened zero    σ = σ
opened (suc m) σ = opened m σ , nothing

asked : (n k : Nat) → Problem k → (b : Branch (k + n)) → Problem (locals b + (k + n))
asked n k cs b = says b ++ lifted (locals b) (map (on-top n k) cs)

solved : (n k : Nat) → Problem k → (z : Found* n k) → Maybe (Store (locals (base (mixed-of z)) + (k + n)))
solved n k cs (σ , (s , l)) = tell-all _ (opened (locals (base l)) (seen n k σ s)) (asked n k cs (base l))

------------------------------------------------------------------------
-- 4. The cases, and the runtime's answers counted by them. A contradiction has no case.

on-store : (m : Nat) {j : Nat} → Mixed j → Maybe (Store (m + j)) → Maybe (Mixed j)
on-store m l nothing  = nothing
on-store m l (just β) = just (on-free (given-part m _ β) l)

free-mixed : (n k : Nat) → Problem k → Found* n k → Maybe (Mixed (k + n))
free-mixed n k cs z = on-store (locals (base (mixed-of z))) (mixed-of z) (solved n k cs z)

groups-of : {j : Nat} → Maybe (Mixed j) → List (Branch j)
groups-of nothing  = []
groups-of (just l) = groups l

free-groups : (n k : Nat) → Problem k → Found* n k → List (Branch (k + n))
free-groups n k cs z = groups-of (free-mixed n k cs z)

count : (n k : Nat) → Problem k → Found* n k → Nat
count n k cs z = total (λ b → completions-of n k cs (as-case z b)) (free-groups n k cs z)

by-tag : (n k : Nat) → Problem k → List (Found* n k) → List (Partial n × Nat)
by-tag n k cs = map λ z → fst z , count n k cs z

counted-now : (n k : Nat) → Keys n → Nat → Problem k → Search* n k → Nat
counted-now n k key f cs t = total (count n k cs) (answers (runtime* n k key f t))
