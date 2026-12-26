{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22H, closed cases with results written by hand, and wrong ways to keep the number.
module CA22H.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys)
open import CA18D.Word using (need)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA20C.Controls using (x ; y ; z ; xyz ; mixed)
open import CA22H.Index
open import CA22H.Exact

private variable
  A : Set

------------------------------------------------------------------------
-- 1. One draw after the other

-- What is left after each of the draws
after : Index → List ID → List Nat
after t []       = count t ∷ []
after t (i ∷ is) = count t ∷ after (put i false t) is

unasked : ID
unasked = true ∷ true ∷ true ∷ true ∷ []

-- x is requested twice and counts once. The second draw of x, and the draw of a key that isn't
-- requested, change nothing.
repeated : after (start 4 (x , y , x , z , tt) []) (x ∷ x ∷ unasked ∷ z ∷ y ∷ []) ≡ 3 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ 0 ∷ []
repeated = refl

preset : after (start 4 (x , y , x , z , tt) ((x , true) ∷ (unasked , false) ∷ [])) (x ∷ y ∷ []) ≡ 2 ∷ 2 ∷ 1 ∷ []
preset = refl

nothing-asked : after (start 0 tt []) (x ∷ []) ≡ 0 ∷ 0 ∷ []
nothing-asked = refl

-- A key can be the beginning of another one.
beginning : after (start 3 ([] , (true ∷ []) , (true ∷ true ∷ []) , tt) []) ((true ∷ []) ∷ [] ∷ (true ∷ true ∷ []) ∷ []) ≡ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []
beginning = refl

------------------------------------------------------------------------
-- 2. Down a tree

mixed-left : left-open 3 [] (start 3 xyz []) (tree mixed) ≡ along [] (ends 3 [] (tree mixed)) 3 xyz
mixed-left = refl

-- The left side draws y as well, and the right side doesn't: y is still open there.
lopsided : Tree Nat
lopsided = choice x (choice y (ret 1) (ret 2)) (ret 3)

lopsided-left : left-open 2 [] (start 3 xyz []) lopsided ≡ (won 1 , 1) ∷ (won 2 , 1) ∷ (won 3 , 2) ∷ []
lopsided-left = refl

stopped : left-open 1 [] (start 3 xyz []) lopsided ≡ (halted , 2) ∷ (won 3 , 2) ∷ []
stopped = refl

------------------------------------------------------------------------
-- 3. Wrong ways

-- The two sides share one index: what the left side draws is missing on the right.
leaking  : Nat → Decisions → Index → Tree A → List (Kind A × Nat) × Index
leakingC : Maybe Bool → Nat → Decisions → Index → ID → Tree A → Tree A → List (Kind A × Nat) × Index
then     : Nat → Decisions → List (Kind A × Nat) × Index → Tree A → List (Kind A × Nat) × Index
leaking f δ t (ret v)        = (won v , count t) ∷ [] , t
leaking f δ t fail           = (lost , count t) ∷ [] , t
leaking f δ t (choice i l r) = leakingC (decided i δ) f δ t i l r
leakingC (just false) f       δ t i l r = leaking f δ t l
leakingC (just true)  f       δ t i l r = leaking f δ t r
leakingC nothing      zero    δ t i l r = (halted , count t) ∷ [] , t
leakingC nothing      (suc f) δ t i l r = then f ((i , true) ∷ δ) (leaking f ((i , false) ∷ δ) (put i false t) l) r
then f δ (es , t) r = (es ++ fst (leaking f δ t r)) , snd (leaking f δ t r)

One-index-enough : Set
One-index-enough = (p : Tree Nat) → fst (leaking 2 [] (start 3 xyz []) p) ≡ left-open 2 [] (start 3 xyz []) p
not-one-index : One-index-enough → ⊥
not-one-index h with h lopsided
... | ()

-- Where both sides draw the same keys the leak doesn't show.
even : Tree Nat
even = choice x (choice y (ret 1) (ret 2)) (choice y (ret 3) (ret 4))

one-index-neighbour : fst (leaking 2 [] (start 3 xyz []) even) ≡ left-open 2 [] (start 3 xyz []) even
one-index-neighbour = refl

-- A bare number, one less for each draw. A key that isn't requested is taken off too, and a
-- number doesn't say whether it was.
Bare-number : Set
Bare-number = (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) → need m ((i , b) ∷ δ) ws ≡ need m δ ws - 1
not-bare : Bare-number → ⊥
not-bare h with h 3 xyz [] unasked true
... | ()

bare-neighbour : need 3 ((y , true) ∷ []) xyz ≡ need 3 [] xyz - 1
bare-neighbour = refl

-- The width of the request is its number of keys.
Width-enough : Set
Width-enough = (m : Nat) (ws : Keys m) → count (start m ws []) ≡ m
not-width : Width-enough → ⊥
not-width h with h 2 (x , x , tt)
... | ()

width-neighbour : count (start 3 xyz []) ≡ 3
width-neighbour = refl
