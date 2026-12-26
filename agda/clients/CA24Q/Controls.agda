{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24Q, closed cases with results written by hand, and two wrong ways to carry a page
-- over refuted.
module CA24Q.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; Decisions ; ret ; choice)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (won ; lost ; halted)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; three ; mixed)
open import CA21G.Controls using (first ; wide ; drawn)
open import CA23E.Carry using (carry)
open import CA23E.Controls using (equal-returns ; late-win ; repeats)
open import CA23E.Wins using (win-index ; gained)
open import CA23H.Page using (page)
open import CA24Q.Refine

private variable
  A : Set

-- The new positions of a page's rows, in their old order
to-where : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List Nat
to-where m ws f g δ t off len = map fst (refined m ws f g δ t off len)

------------------------------------------------------------------------
-- 1. The smallest page that is scattered: two keys, and the tree draws the second one first.

xy : Keys 2
xy = x , y , tt

second : Tree Nat
second = choice y (ret 1) (ret 2)

-- Rows 0 and 1 go to 0 and 2. Another row now stands between them.
scattered : refined 2 xy 0 1 [] second 0 2 ≡ (0 , (false , false , tt) , (y , false) ∷ [] , won 1) ∷ (2 , (false , true , tt) , (y , true) ∷ [] , won 2) ∷ []
scattered = refl

-- All four rows stay in one piece.
whole-stays : to-where 2 xy 0 1 [] second 0 4 ≡ 0 ∷ 2 ∷ 1 ∷ 3 ∷ []
whole-stays = refl

-- Where a page can begin or end, before and after
clean-numbers : (map (clean 2 xy 0 [] second) (first 6) ≡ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ [])
              × (map (clean 2 xy 1 [] second) (first 6) ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])
clean-numbers = refl , refl

-- The condition isn't necessary: this page is cut at both sides, and its two rows only change places.
lucky : (to-where 2 xy 0 1 [] second 1 2 ≡ 2 ∷ 1 ∷ []) × (keeps-interval 2 xy 0 [] second 1 2 ≡ false)
lucky = refl , refl

------------------------------------------------------------------------
-- 2. The review's three bits, with one unit and then two. Both sides are halted before.

three-pages : (to-where 3 xyz 1 1 [] (tree three) 4 4 ≡ 4 ∷ 6 ∷ 5 ∷ 7 ∷ []) × (keeps-interval 3 xyz 1 [] (tree three) 4 4 ≡ true)
            × (to-where 3 xyz 1 1 [] (tree three) 2 4 ≡ 2 ∷ 3 ∷ 4 ∷ 6 ∷ []) × (keeps-interval 3 xyz 1 [] (tree three) 2 4 ≡ false)
three-pages = refl , refl , refl , refl

-- Past the end, across the end, and no rows
edges : (refined 3 xyz 1 1 [] (tree three) 8 2 ≡ []) × (to-where 3 xyz 1 1 [] (tree three) 7 5 ≡ 7 ∷ []) × (refined 3 xyz 1 1 [] (tree three) 3 0 ≡ [])
edges = refl , refl , refl

first-two : List A → List A
first-two (a ∷ b ∷ _) = a ∷ b ∷ []
first-two ps          = ps

-- A finished end can be cut anywhere. Its rows have the same numbers, routes and ends.
finished-cut : (first-two (refined 3 xyz 1 1 [] equal-returns 2 6) ≡ (2 , row false true false , (x , false) ∷ [] , won 7) ∷ (3 , row false true true , (x , false) ∷ [] , won 7) ∷ [])
             × (keeps-interval 3 xyz 1 [] equal-returns 2 6 ≡ true) × (to-where 3 xyz 1 1 [] equal-returns 2 6 ≡ 2 ∷ 3 ∷ 4 ∷ 6 ∷ 5 ∷ 7 ∷ [])
finished-cut = refl , refl , refl

-- Failures, successes and halted rows on one page, and still too little fuel for the last draw
three-ends : refined 3 xyz 1 1 [] (tree mixed) 3 4
           ≡ (3 , row false true true , (x , false) ∷ [] , lost)
           ∷ (4 , row true false false , (x , true) ∷ (y , false) ∷ [] , won 2) ∷ (5 , row true false true , (x , true) ∷ (y , false) ∷ [] , won 2)
           ∷ (6 , row true true false , (x , true) ∷ (y , true) ∷ [] , halted) ∷ []
three-ends = refl

-- The request names x twice, and x was decided before.
repeated : to-where 3 (x , x , z , tt) 0 1 [] repeats 0 5 ≡ 0 ∷ 2 ∷ 1 ∷ 3 ∷ []
repeated = refl
preset : to-where 3 xyz 0 1 ((x , true) ∷ []) (tree three) 1 9 ≡ 2 ∷ 1 ∷ 3 ∷ []
preset = refl

------------------------------------------------------------------------
-- 3. The numbers among the winners change, although the page and its rows stay.

late-winners : (refined 3 xyz 1 1 [] late-win 4 2 ≡ (4 , row true false false , (x , true) ∷ [] , won 2) ∷ (5 , row true false true , (x , true) ∷ [] , won 2) ∷ [])
             × (map (win-index 3 xyz 1 [] late-win) (4 ∷ 5 ∷ []) ≡ 0 ∷ 1 ∷ [])
             × (map (win-index 3 xyz 2 [] late-win) (to-where 3 xyz 1 1 [] late-win 4 2) ≡ 2 ∷ 3 ∷ [])
             × (map (gained 3 xyz 1 1 [] late-win) (4 ∷ 5 ∷ 6 ∷ 7 ∷ []) ≡ 2 ∷ 2 ∷ 2 ∷ 2 ∷ [])
late-winners = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. Wrong: read the same numbers again, and take what stands there for the old rows.

reread : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List (Moved m A)
reread m ws f g δ t off len = numbered off (page m ws (f + g) δ t off len)

Reread-right : Set
Reread-right = (t : Tree Nat) (off len : Nat) → reread 2 xy 0 1 [] t off len ≡ refined 2 xy 0 1 [] t off len
not-reread : Reread-right → ⊥
not-reread h with h second 0 2
... | ()

reread-neighbour : (reread 2 xy 0 1 [] second 0 1 ≡ refined 2 xy 0 1 [] second 0 1) × (reread 2 xy 0 1 [] (choice x (ret 1) (ret 2)) 0 4 ≡ refined 2 xy 0 1 [] (choice x (ret 1) (ret 2)) 0 4)
reread-neighbour = refl , refl

-- Wrong: carry the first row, and count on from there.
count-on : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List Nat
count-on m ws f g δ t off len = go len (carry m ws f g δ t off)
  where
  go : Nat → Nat → List Nat
  go zero    k = []
  go (suc n) k = k ∷ go n (suc k)

Count-on-right : Set
Count-on-right = (t : Tree Nat) (off len : Nat) → count-on 2 xy 0 1 [] t off len ≡ to-where 2 xy 0 1 [] t off len
not-count-on : Count-on-right → ⊥
not-count-on h with h second 0 2
... | ()

count-on-neighbour : (count-on 2 xy 0 1 [] second 1 1 ≡ to-where 2 xy 0 1 [] second 1 1) × (count-on 3 xyz 1 1 [] equal-returns 1 3 ≡ to-where 3 xyz 1 1 [] equal-returns 1 3)
count-on-neighbour = refl , refl

------------------------------------------------------------------------
-- 5. The request leaves y out. The sizes are wrong, and the two ways differ.

uncovered : (map fst (refined 1 (x , tt) 1 0 [] second 0 4) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []) × (map fst (row-by-row 1 (x , tt) 1 0 [] second 0 4) ≡ 0 ∷ 1 ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 6. A request of 64 keys, computed inside Agda: two rows at the middle of the table

wide-page : (to-where 64 (wide 64 0) 0 1 [] drawn 9223372036854775807 2 ≡ 13835058055282163711 ∷ 4611686018427387904 ∷ [])
          × (keeps-interval 64 (wide 64 0) 0 [] drawn 9223372036854775807 2 ≡ false)
          × (keeps-interval 64 (wide 64 0) 1 [] drawn 9223372036854775807 2 ≡ false)
          × (keeps-interval 64 (wide 64 0) 1 [] drawn 5 9223372036854775803 ≡ true)
wide-page = refl , refl , refl , refl
