{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22D, closed cases with results written by hand, and wrong ways to count refuted.
module CA22D.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA14C.Program
open import CA15C.Finite using (size)
open import CA18D.Word using (need ; length)
open import CA19B.Plan
open import CA19B.Table using (power)
open import CA19B.Words using (stopped)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (Covers)
open import CA20D.Account
open import CA20D.Controls using (a ; b ; c ; leaf ; number ; inside)
open import CA20D.Depth using (nested ; in-one-block ; key ; keys-down)
open import CA22D.Stands
open import CA22D.Weight

abc : Keys 3
abc = a , b , c , tt

items : Nat → Plan Nat → List (Held Nat)
items f p = waiting (account f [] [] p)

halted-now : Nat → Plan Nat → List Route
halted-now f p = halted-routes (ends f [] (tree p))

------------------------------------------------------------------------
-- 1. A block of three keys, of which two are paid. One item, four halted ends, and all eight
-- assignments: the two paid bits are not among the decisions that the item keeps.

inside-ends : (each (items 2 inside) (stands-for []) ≡ ((a , false) ∷ (b , false) ∷ []) ∷ ((a , false) ∷ (b , true) ∷ []) ∷ ((a , true) ∷ (b , false) ∷ []) ∷ ((a , true) ∷ (b , true) ∷ []) ∷ [])
            × (halted-now 2 inside ≡ each (items 2 inside) (stands-for []))
inside-ends = refl , refl

inside-weight : (halting 3 abc 2 [] inside ≡ tally 8 1) × (size (halted-table 3 abc 2 [] inside) ≡ 8) × (halting 3 abc 3 [] inside ≡ tally 0 0)
inside-weight = refl , refl , refl

-- The smallest case: two keys, one of them paid
smallest : Plan Nat
smallest = block 2 (a , b , tt) [] λ _ → 0

-- Wrong: an item is one halted end.
OneEach : Set
OneEach = (p : Plan Nat) (f : Nat) → length (items f p) ≡ length (halted-now f p)
not-one-each : OneEach → ⊥
not-one-each h with h smallest 1
... | ()

-- Wrong: the paid keys are decided for the whole item.
less-paid : (m : Nat) → Keys m → List (Held Nat) → Nat
less-paid m ws []       = 0
less-paid m ws (h ∷ hs) = power (minus (need m (decisions h) ws) (paid-in h)) + less-paid m ws hs

LessPaid : Set
LessPaid = (p : Plan Nat) (f : Nat) → less-paid 2 (a , b , tt) (items f p) ≡ sum (halting 2 (a , b , tt) f [] p)
not-less-paid : LessPaid → ⊥
not-less-paid h with h smallest 1
... | ()

-- No unit paid: then both would do.
unnoticed : (length (items 0 smallest) ≡ length (halted-now 0 smallest)) × (less-paid 2 (a , b , tt) (items 0 smallest) ≡ 4) × (halting 2 (a , b , tt) 0 [] smallest ≡ tally 4 1)
unnoticed = refl , refl , refl

------------------------------------------------------------------------
-- 2. A key that is split twice, and one that was decided before the run

again : Plan Nat
again = split a (split a (split b (leaf 1) (leaf 2)) (leaf 3)) (leaf 4)

again-dropped : (each (items 1 again) (λ h → position h ∷ []) ≡ ((a , false) ∷ (a , false) ∷ []) ∷ [])
              × (each (items 1 again) (stands-for []) ≡ ((a , false) ∷ []) ∷ [])
              × (halted-now 1 again ≡ ((a , false) ∷ []) ∷ [])
              × (halting 2 (a , b , tt) 1 [] again ≡ tally 2 1)
again-dropped = refl , refl , refl , refl

before-run : (each (waiting (account 0 ((a , false) ∷ []) [] again)) (stands-for ((a , false) ∷ [])) ≡ [] ∷ [])
           × (halting 2 (a , b , tt) 0 ((a , false) ∷ []) again ≡ tally 2 1)
before-run = refl , refl

-- Wrong: the position is the route of the end.
AsRoute : Set
AsRoute = (p : Plan Nat) (f : Nat) → each (items f p) (λ h → map (position h ++_) (prefixes h)) ≡ halted-now f p
not-as-route : AsRoute → ⊥
not-as-route h with length-of (h again 1)
  where
  head-length : List Route → Nat
  head-length []      = 0
  head-length (r ∷ _) = length r
  length-of : {xs ys : List Route} → xs ≡ ys → head-length xs ≡ head-length ys
  length-of refl = refl
... | ()

------------------------------------------------------------------------
-- 3. A guard that no row satisfies. The block has to be paid all the same, so its assignments
-- halt. The weight says how many halt, and not how many may still win.

hopeless : Plan Nat
hopeless = block 2 (a , b , tt) (var (inl tt) ≠ var (inl tt) ∷ []) λ _ → 0

hopeless-weighs : (halting 2 (a , b , tt) 1 [] hopeless ≡ tally 4 1) × (length (halted-now 1 hopeless) ≡ 2)
                × (told-by (resume-all 1 (account 1 [] [] hopeless)) ≡ outcome [] exhausted)
hopeless-weighs = refl , refl , refl

MayWin : Set
MayWin = (p : Plan Nat) (f : Nat) → sum (halting 2 (a , b , tt) f [] p) ≡ length (answers (search 2 [] (tree p)))
not-may-win : MayWin → ⊥
not-may-win h with h hopeless 1
... | ()

------------------------------------------------------------------------
-- 4. The depth family: three keys and one unit. As nested splits it has two items, where the
-- flat list has eight branches. As one block it has one item. The weight is eight each time.

depth : (halting 3 (keys-down 3) 1 [] (nested 3 number) ≡ tally 8 2)
      × (length (stopped 1 [] (nested 3 number)) ≡ 8)
      × (halting 3 (keys-down 3) 1 [] (in-one-block 3 number) ≡ tally 8 1)
      × (halted-now 1 (nested 3 number) ≡ halted-now 1 (in-one-block 3 number))
depth = refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. The caller's word. A key that the plan doesn't draw doubles the weight, and one that
-- stands twice changes nothing.

other-words : (halting 3 abc 1 [] smallest ≡ tally 8 1) × (halting 3 (a , b , a , tt) 1 [] smallest ≡ tally 4 1)
other-words = refl , refl

-- A word that leaves out a key of the plan: the weights no longer count the table. With `a`
-- not named, every assignment has it `false` and goes to the leaf.
beside : Plan Nat
beside = split a (leaf 1) (split b (leaf 2) (leaf 3))

not-covered : (sum (halting 1 (b , tt) 1 [] beside) ≡ 2) × (size (halted-table 1 (b , tt) 1 [] beside) ≡ 0) × (Covers 1 (b , tt) [] (tree beside) → ⊥)
not-covered = refl , refl , λ { ((inl _ , ()) , _) ; ((inr () , _) , _) }

-- With the whole word the sum is right again.
covered-again : (halting 2 (a , b , tt) 1 [] beside ≡ tally 2 1) × (size (halted-table 2 (a , b , tt) 1 [] beside) ≡ 2)
covered-again = refl , refl
