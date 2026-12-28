{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30T, closed cases with results written by hand, for all three ways and the two rules, and
-- two wrong ways to switch.
module CA30T.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Controls using (x ; y)
open import CA22H.Index using (start)
open import CA25F.Select using (Won)
open import CA27P.Controls using (two-keys ; turns)
open import CA30T.Switch

private variable
  A : Set

-- `turns` draws y first and then x, and both are requested.
covered : (f : Nat) → Allowed 2 (x , y , tt) [] f turns
covered f = (inr (inl tt) , refl) , ((inl tt , refl) , tt , tt) , ((inl tt , refl) , tt , tt)

-- The three ways, and both rules with limits that send them to each side
five : (f : Nat) → List Nat → List (List (Maybe (Won 2 Nat)))
five f ks = a (by-search (covered f)) ∷ a one-by-one ∷ a together ∷ switched usual 2 (x , y , tt) [] f turns ks ∷ switched (limits 0 65536 0) 2 (x , y , tt) [] f turns ks
          ∷ with-search usual 2 (x , y , tt) [] f turns (just (covered f)) ks ∷ checked usual 2 (x , y , tt) [] f turns ks ∷ []
  where
  a : Way (Allowed 2 (x , y , tt) [] f turns) → List (Maybe (Won 2 Nat))
  a w = answers 2 (x , y , tt) [] f turns w ks

seven-times : {B : Set} → B → List B
seven-times b = b ∷ b ∷ b ∷ b ∷ b ∷ b ∷ b ∷ []

------------------------------------------------------------------------
-- 1. By hand

-- Repeated numbers in no order, and a miss at the end
in-any-order : five 2 (3 ∷ 0 ∷ 3 ∷ 1 ∷ 0 ∷ 4 ∷ [])
  ≡ seven-times (just (two-keys true true , (y , true) ∷ (x , true) ∷ [] , 2) ∷ just (two-keys false false , (y , false) ∷ (x , false) ∷ [] , 1)
               ∷ just (two-keys true true , (y , true) ∷ (x , true) ∷ [] , 2) ∷ just (two-keys false true , (y , true) ∷ (x , false) ∷ [] , 2)
               ∷ just (two-keys false false , (y , false) ∷ (x , false) ∷ [] , 1) ∷ nothing ∷ [])
in-any-order = refl

-- No number, and too little fuel for any path
nothing-there : (five 2 [] ≡ seven-times []) × (five 1 (0 ∷ 0 ∷ []) ≡ seven-times (nothing ∷ nothing ∷ []))
nothing-there = refl , refl

-- The rule, with 1,000 rows. Two numbers are always together here, and three only if a hundred
-- times their distance is less than the rows. The distance is the one between the outer two, in
-- any order, and a miss doesn't count.
u : Limits
u = limits 2 100 4

choices : (two-way {⊤} u 1000 (900 ∷ 0 ∷ []) ≡ together) × (two-way {⊤} u 1000 (507 ∷ 500 ∷ 509 ∷ []) ≡ together) × (two-way {⊤} u 1000 (507 ∷ 500 ∷ 510 ∷ []) ≡ one-by-one)
        × (two-way {⊤} u 1000 (507 ∷ 500 ∷ 509 ∷ 1000 ∷ []) ≡ together) × (two-way {⊤} u 1000 (900 ∷ 5000 ∷ 0 ∷ []) ≡ together)
        × (two-way {⊤} u 1000 (507 ∷ 500 ∷ 509 ∷ 0 ∷ []) ≡ one-by-one)
choices = refl , refl , refl , refl , refl , refl

-- The check finds the proof, also for a key that was decided before, and refuses a plan with
-- another key. Then the answers don't come from the search.
found-out : {P : Set} → Maybe P → Bool
found-out (just _) = true
found-out nothing  = false

checks : (found-out (asks-only 2 (x , y , tt) [] turns) ≡ true) × (found-out (asks-only 1 (y , tt) ((x , true) ∷ []) turns) ≡ true) × (found-out (asks-only 1 (y , tt) [] turns) ≡ false)
       × (checked usual 1 (y , tt) [] 2 turns (0 ∷ 1 ∷ []) ≡ answers 1 (y , tt) [] 2 turns one-by-one (0 ∷ 1 ∷ []))
checks = refl , refl , refl , refl

-- Four ends are few enough for the search, and five are not.
ends-held : (at-most (Limits.held u) (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ true) × (at-most (Limits.held u) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡ false)
ends-held = refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose

-- The search is taken without a proof that the request covers the plan.
unchecked : (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) → List Nat → List (Maybe (Won m A))
unchecked m ws δ f p = searched m ws δ f p (start m ws δ)

-- Only y is requested, and the plan also draws x.
not-covered : Allowed 1 (y , tt) [] 2 turns → ⊥
not-covered (_ , ((inl tt , ()) , _) , _)
not-covered (_ , ((inr () , _) , _) , _)

unchecked-fails : unchecked 1 (y , tt) [] 2 turns (0 ∷ 1 ∷ []) ≡ answers 1 (y , tt) [] 2 turns one-by-one (0 ∷ 1 ∷ []) → ⊥
unchecked-fails ()

unchecked-neighbour : unchecked 2 (x , y , tt) [] 2 turns (0 ∷ 1 ∷ []) ≡ answers 2 (x , y , tt) [] 2 turns one-by-one (0 ∷ 1 ∷ [])
unchecked-neighbour = refl

-- A number that was just answered is not answered again.
unrepeated : List Nat → List Nat
unrepeated []       = []
unrepeated (k ∷ ks) = k ∷ after k ks
  where
  same : Nat → Nat → Bool
  same zero    zero    = true
  same (suc j) (suc k) = same j k
  same _       _       = false
  after : Nat → List Nat → List Nat
  keep  : Bool → Nat → List Nat → List Nat
  after j []       = []
  after j (k ∷ ks) = keep (same j k) k ks
  keep true  k ks = after k ks
  keep false k ks = k ∷ after k ks

merged : (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) → List Nat → List (Maybe (Won m A))
merged m ws δ f p ks = switched usual m ws δ f p (unrepeated ks)

merged-fails : merged 2 (x , y , tt) [] 2 turns (1 ∷ 1 ∷ 0 ∷ []) ≡ switched usual 2 (x , y , tt) [] 2 turns (1 ∷ 1 ∷ 0 ∷ []) → ⊥
merged-fails ()

-- Right if no number stands next to itself
merged-neighbour : merged 2 (x , y , tt) [] 2 turns (1 ∷ 0 ∷ 1 ∷ []) ≡ switched usual 2 (x , y , tt) [] 2 turns (1 ∷ 0 ∷ 1 ∷ [])
merged-neighbour = refl
