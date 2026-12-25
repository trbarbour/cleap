{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15A, closed cases with results written by hand, and clients that may not use
-- the solver.
module CA15A.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_; iso; to; from; cong; trans; sym)
open import Kics.Runtime hiding (every)
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract
open import CA14C.Controls using (a; b; two; two-distinct; twice; x; y; ⟨_,_⟩; first-bit; contradiction; unequal; early-failure; earlier)
import CA13H.Language as S
open import CA13H.Store using (start)
open import CA13H.Query using (hide)
open import CA13H.Enumerate using (listed; listed?)
open import CA15A.Translate
open import CA15A.Solve
open import CA15A.Client
open import CA15A.Reorder

self : {n : Nat} → Bits n → Bits n
self β = β

------------------------------------------------------------------------
-- 1. The first bit drawn is the oldest unknown, and the order comes out right.

ages : (age 2 (inl tt) ≡ inr (inl tt)) × (age 2 (inr (inl tt)) ≡ inl tt)
ages = refl , refl

unequal-solved : by-store 2 unequal ≡ ⟨ false , true ⟩ ∷ ⟨ true , false ⟩ ∷ []
unequal-solved = refl

-- Three bits, with a constant on the left and an alias against the order of age
three : Guards 3
three = bit true ≐ var (inr (inl tt)) ∷ var (inr (inr (inl tt))) ≠ var (inl tt) ∷ []
three-solved : by-store 3 three ≡ (false , true , true , tt) ∷ (true , true , false , tt) ∷ []
three-solved = refl

------------------------------------------------------------------------
-- 2. No variables. A false constant can't be told to a store without unknowns: every
-- problem that it can be given has the one solution. So the translation says `nothing`.

none-solved : (by-store 0 (bit true ≐ bit true ∷ []) ≡ tt ∷ []) × (by-store 0 (bit true ≐ bit false ∷ []) ≡ [])
none-solved = refl , refl

no-problem : problem 0 (bit true ≐ bit false ∷ []) ≡ nothing
no-problem = refl
always-solved : (cs : S.Problem 0) → S.All 0 tt cs
always-solved []                 = tt
always-solved ((() S.is _) ∷ cs)
always-solved ((() S.≐ _) ∷ cs)
always-solved ((() S.≢ _) ∷ cs)

------------------------------------------------------------------------
-- 3. An unsatisfiable condition. The solver's `nothing` holds at any fuel. The search's
-- status doesn't follow from it.

refuted : store 2 contradiction ≡ nothing
refuted = refl
one-below : (search 1 [] (program 2 two contradiction self) ≡ outcome [] cut) × (search 2 [] (program 2 two contradiction self) ≡ outcome [] exhausted)
one-below = refl , refl

-- So agreement with enough fuel doesn't carry over to every fuel, although here even
-- the answers are the same at both.
no-transfer : ((f : Nat) → search f [] (program 2 two contradiction self) ≡ outcome (map self (by-store 2 contradiction)) exhausted) → ⊥
no-transfer h with h 1
... | ()

-- With models, at one unit less, the answers differ too.
answers-differ : (answers (search 1 [] (program 2 two unequal self)) ≡ []) × (size (by-store 2 unequal) ≡ 2)
answers-differ = refl , refl

------------------------------------------------------------------------
-- 4. A hidden bit that stays open. The condition speaks of the first bit only.

first-true : Guards 2
first-true = x ≐ bit true ∷ []

-- The two rows look the same, and the search returns the value twice.
kept : map (see 2 first-bit) (by-store 2 first-true) ≡ (true , tt) ∷ (true , tt) ∷ []
kept = refl
kept-search : search 2 [] (program 2 two first-true (see 2 first-bit)) ≡ outcome ((true , tt) ∷ (true , tt) ∷ []) exhausted
kept-search = refl

-- Hiding the bit in the store, before reading out, leaves one. As a set it is right.
hidden-first : Maybe (List (Bits 1))
hidden-first with store 2 first-true
... | nothing = nothing
... | just σ  = just (map (row 1) (listed 1 (hide 1 1 σ)))
lost : hidden-first ≡ just ((true , tt) ∷ [])
lost = refl

-- So does removing repeated values after the projection. The values may come from rows
-- that differ in a bit that the condition does read.
alone : List Bool → List Bool
alone []           = []
alone (c ∷ [])     = c ∷ []
alone (c ∷ e ∷ cs) = keep-if (flip (same-bit c e)) c (alone (e ∷ cs))

agree : Bits 2 → Bool
agree (p , q , _) = same-bit p q
agree-twice : (map agree (by-store 2 (x ≐ y ∷ [])) ≡ true ∷ true ∷ []) × (answers (search 2 [] (program 2 two (x ≐ y ∷ []) agree)) ≡ true ∷ true ∷ [])
agree-twice = refl , refl
agree-once : alone (map agree (by-store 2 (x ≐ y ∷ []))) ≡ true ∷ []
agree-once = refl

------------------------------------------------------------------------
-- 5. Keys. The solver doesn't see them, so any two distinct ones will do, in any order.

crossed-keys : Keys 2
crossed-keys = b , a , tt
crossed-distinct : Distinct 2 crossed-keys
crossed-distinct = (refl , tt) , tt , tt

any-keys : (search 2 [] (program 2 crossed-keys unequal self) ≡ outcome (by-store 2 unequal) exhausted)
         × (search 2 [] (program 2 two unequal self) ≡ outcome (by-store 2 unequal) exhausted)
any-keys = refl , refl

-- A repeated key, or one that was decided, loses rows that the solver lists.
not-repeated : Stands 2 [] twice → ⊥
not-repeated s with fst (keys-exactly 2 [] twice) s
... | ((() , _) , _) , _

not-decided : Stands 2 earlier two → ⊥
not-decided s with fst (keys-exactly 2 earlier two) s
... | _ , () , _

------------------------------------------------------------------------
-- 6. The bits numbered in the other order: the same occurrences, and another list

swap : Bits 2 → Bits 2
swap (p , q , _) = q , p , tt
other : Var 2 → Var 2
other (inl _)       = inr (inl tt)
other (inr (inl _)) = inl tt

crossed : Matching 2
crossed = record { drawn = iso swap swap (λ _ → refl) (λ _ → refl) ; name = other ; looks = λ { β (inl _) → refl ; β (inr (inl _)) → refl } }

other-list : (through crossed [] ≡ ⟨ false , false ⟩ ∷ ⟨ true , false ⟩ ∷ ⟨ false , true ⟩ ∷ ⟨ true , true ⟩ ∷ [])
           × (by-store 2 []      ≡ ⟨ false , false ⟩ ∷ ⟨ false , true ⟩ ∷ ⟨ true , false ⟩ ∷ ⟨ true , true ⟩ ∷ [])
other-list = refl , refl

-- The second position goes to the third.
moved : to (permutation crossed [] ⟨ true , false ⟩) (inr (inl refl)) ≡ inr (inr (inl refl))
moved = refl

not-the-outcome : search 2 [] (program 2 two [] self) ≡ outcome (through crossed []) exhausted → ⊥
not-the-outcome ()

------------------------------------------------------------------------
-- 7. A test between the draws. With a failure that comes early, one unit of fuel is
-- enough, and comparing the fuel with the number of bits gives the wrong status.

early-client : (search 1 [] early-failure ≡ outcome [] exhausted) × (at-fuel {n = 2} {1} (≤-or-more 2 1) (by-store 2 contradiction) ≡ outcome [] cut)
early-client = refl , refl

------------------------------------------------------------------------
-- 8. The two maps on one path: right at `a`, left at `b`

there : Member 2 (store 2 unequal) ((tt , true) , false)
there = to (path≅member 2 [] two two-distinct (none-decided 2 two) unequal ((tt , true) , false)) (inr (inl refl))
and-back : from (path≅member 2 [] two two-distinct (none-decided 2 two) unequal ((tt , true) , false)) there ≡ inr (inl refl)
and-back = refl
