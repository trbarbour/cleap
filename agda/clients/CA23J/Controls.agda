{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23J, closed cases with results written by hand, and wrong accounts refuted.
module CA23J.Controls where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; answers ; search ; decided)
open import CA14C.Program using (Keys)
open import CA18D.Word using (shut ; shut-more)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (Covers ; covers)
open import CA20C.Order using (assignments ; by-path)
open import CA20C.Controls using (x ; y ; z ; xyz ; three ; three-asks ; sevens ; skipping ; again ; given)
open import CA23J.Demand
open import CA23J.Front
open import CA23J.Choose

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The three bits: `x`, then `y` after false and `z` after true

three-covered : Covers 3 xyz [] (tree three)
three-covered = covers 3 xyz [] three three-asks

-- No fuel: no split is paid for, and the request stays as it is. One unit: `x` goes first.
-- Two units: `y` must come before `z`, and `z` before `y`.
three-chosen : (chosen 3 xyz 0 [] (tree three) ≡ just xyz) × (chosen 3 (z , y , x , tt) 1 [] (tree three) ≡ just (x , z , y , tt)) × (chosen 3 xyz 2 [] (tree three) ≡ nothing)
three-chosen = refl , refl , refl

three-opposed : Opposed (Reaches 2 [] (tree three))
three-opposed = ((x , false) ∷ [] , y) , ((x , true) ∷ [] , z) , (inr (inl (inl (refl , refl))) , inr (inr (inl (refl , refl)))) , same , λ ()
  where
  same : (k : ID) → shut ((x , false) ∷ []) k ≡ shut ((x , true) ∷ []) k
  same k = trans (shut-more x false [] k) (sym (shut-more x true [] k))

-- So no request at all: also none that names a key twice, or more keys.
three-refused : (m : Nat) (ws : Keys m) → Literal m ws 2 [] (tree three) → ⊥
three-refused = cycle-refuses 2 [] (tree three) three-opposed

-- `x` was decided: one branch is left, and its key goes first.
three-preset : (chosen 3 xyz 1 ((x , true) ∷ []) (tree three) ≡ just (z , x , y , tt)) × (chosen 3 xyz 1 ((x , false) ∷ []) (tree three) ≡ just (y , x , z , tt))
three-preset = refl , refl

------------------------------------------------------------------------
-- 2. An unused key, a key that is requested twice, and a branch that is never entered

-- `skipping` draws `x` and then `z`. The unused `y` goes behind them.
unused : (chosen 3 xyz 2 [] (tree skipping) ≡ just (x , z , y , tt)) × Literal 3 (x , z , y , tt) 2 [] (tree skipping)
unused = refl , refl

unused-before : Literal 3 xyz 2 [] (tree skipping) → ⊥
unused-before ()

-- Both positions of `x` go to the front, and none is lost.
twice : (chosen 3 (y , x , x , tt) 1 [] (tree again) ≡ just (x , x , y , tt)) × Literal 3 (x , x , y , tt) 1 [] (tree again)
twice = refl , refl

-- The split on `z` before `y` would need `x` to be true and false.
dead : Tree Nat
dead = choice x (choice y (ret 0) (ret 1)) (choice x (choice z (ret 2) (ret 3)) (choice y (ret 4) (ret 5)))

unreachable : (chosen 3 (z , y , x , tt) 2 [] dead ≡ just (x , y , z , tt)) × Literal 3 xyz 2 [] dead
unreachable = refl , refl

-- An early end on one side leaves the order to the other one.
one-sided : Tree Nat
one-sided = choice x fail (choice z (ret 0) (choice y (ret 1) (ret 2)))

short-side : chosen 3 xyz 3 [] one-sided ≡ just (x , z , y , tt)
short-side = refl

------------------------------------------------------------------------
-- 3. Wrong accounts

-- The keys of the first path only
first-path  : Nat → Decisions → Tree A → List ID
first-pathC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List ID
first-path f δ (ret _)        = []
first-path f δ fail           = []
first-path f δ (choice i l r) = first-pathC (decided i δ) f δ i l r
first-pathC (just false) f       δ i l r = first-path f δ l
first-pathC (just true)  f       δ i l r = first-path f δ r
first-pathC nothing      zero    δ i l r = []
first-pathC nothing      (suc f) δ i l r = i ∷ first-path f ((i , false) ∷ δ) l

by-first-path : (m : Nat) → Keys m → Nat → Decisions → Tree A → Keys m
by-first-path m ws f δ t = arrange m (first-path f δ t) ws

First-path-suffices : Set
First-path-suffices = (f : Nat) (t : Tree Nat) → Literal 3 (by-first-path 3 xyz f [] t) f [] t

first-path-neighbour : Literal 3 (by-first-path 3 (z , y , x , tt) 2 [] dead) 2 [] dead
first-path-neighbour = refl

-- The first path ends at once here and says nothing about `z` and `y`.
not-first-path : First-path-suffices → ⊥
not-first-path h with h 3 one-sided
... | ()

-- Returned values. Four times 7: read in any order the results are the same, and no request
-- puts the rows in order.
no-order-of-sevens : (chosen 3 xyz 2 [] (tree sevens) ≡ nothing)
                   × (given 3 xyz [] sevens (by-path 3 xyz [] (ends 2 [] (tree sevens))) ≡ given 3 xyz [] sevens (assignments 3 xyz []))
no-order-of-sevens = refl , refl

rises : List Nat → Bool
rises (m ∷ ns@(n ∷ _)) = below m n && rises ns
  where
  below : Nat → Nat → Bool
  below zero    n       = true
  below (suc m) zero    = false
  below (suc m) (suc n) = below m n
rises _                = true

Rising-results-suffice : Set
Rising-results-suffice = (t : Tree Nat) → rises (answers (search 2 [] t)) ≡ true → Σ (Keys 3) λ ws → Literal 3 ws 2 [] t

-- 0, 1, 2, 3 on the four paths of the three bits
not-rising-results : Rising-results-suffice → ⊥
not-rising-results h = let ws , e = h (tree three) refl in three-refused 3 ws e

-- More fuel can undo an order: right with one unit, and with two there is none.
More-fuel-keeps : Set
More-fuel-keeps = (ws : Keys 3) (f : Nat) (t : Tree Nat) → Literal 3 ws f [] t → Literal 3 ws (suc f) [] t

not-more-fuel : More-fuel-keeps → ⊥
not-more-fuel h = three-refused 3 xyz (h xyz 1 (tree three) refl)

-- Less fuel keeps it.
less-keeps : Literal 3 (x , z , y , tt) 1 [] (tree skipping) × Literal 3 (x , z , y , tt) 0 [] (tree skipping)
less-keeps = with-less 3 (x , z , y , tt) 1 1 [] (tree skipping) refl , with-less 3 (x , z , y , tt) 2 0 [] (tree skipping) refl

------------------------------------------------------------------------
-- 4. The two demands of the review's tree

yes-both : Demand (λ _ → ⊤) 2 [] (tree three) y z × Demand (λ _ → ⊤) 2 [] (tree three) z y
yes-both = two-demands (λ _ → ⊤) 2 [] (tree three) three-opposed tt tt

-- Before the root's split nothing opposes: `x` before the two others is all that is asked with one unit.
xyz-meets : Meets 3 xyz 1 [] (tree three)
xyz-meets = paid-meets 3 xyz 1 [] (tree three) (refl , tt , tt)
