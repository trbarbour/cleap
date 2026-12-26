{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25H, closed cases with results written by hand, and two wrong updates refuted.
module CA25H.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (tree)
open import CA20C.Assign using (assigned)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; three)
open import CA20C.Ends using (won ; lost ; halted ; ends)
open import CA21G.Controls using (wide)
open import CA21G.Exact using (all-places)
open import CA21G.Position using (Place)
open import CA23E.Controls using (late-win)
open import CA23H.Page using (page)
open import CA24L.Controls using (opposed ; xy ; crossing ; kinds)
open import CA24L.Slice using (slice)
open import CA25H.Exact using (successes)
open import CA25H.Follow

private variable
  A : Set

-- A page opened with `f` units and brought up to `f + g`
kept-page : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (k n : Nat) → List (Place m A)
kept-page m ws f g δ t k n = seen (refreshed m ws δ g (opened m ws f δ t k n))

------------------------------------------------------------------------
-- 1. Three rows of CA24L's tree, with one unit, two and three. The rows stay, and the routes
-- grow at their ends: z before y.

one-unit : seen (opened 3 xyz 1 [] opposed 5 3)
  ≡ (row true false true , (x , true) ∷ [] , halted) ∷ (row true true false , (x , true) ∷ [] , halted) ∷ (row true true true , (x , true) ∷ [] , halted) ∷ []
one-unit = refl

two-units : kept-page 3 xyz 1 1 [] opposed 5 3
  ≡ (row true false true , (x , true) ∷ (z , true) ∷ [] , halted) ∷ (row true true false , (x , true) ∷ (z , false) ∷ [] , halted)
  ∷ (row true true true , (x , true) ∷ (z , true) ∷ [] , halted) ∷ []
two-units = refl

three-units : kept-page 3 xyz 1 2 [] opposed 5 3
  ≡ (row true false true , (x , true) ∷ (z , true) ∷ (y , false) ∷ [] , won 5) ∷ (row true true false , (x , true) ∷ (z , false) ∷ (y , true) ∷ [] , won 6)
  ∷ (row true true true , (x , true) ∷ (z , true) ∷ (y , true) ∷ [] , won 7) ∷ []
three-units = refl

in-two-steps : seen (refreshed 3 xyz [] 1 (refreshed 3 xyz [] 1 (opened 3 xyz 1 [] opposed 5 3))) ≡ kept-page 3 xyz 1 2 [] opposed 5 3
in-two-steps = refl

-- A finished row, a halted one that fails and one that wins
patchy : Tree Nat
patchy = choice x (ret 9) (choice y fail (ret 3))

each-change : (kinds (kept-page 2 xy 1 0 [] patchy 1 3) ≡ won 9 ∷ halted ∷ halted ∷ []) × (kinds (kept-page 2 xy 1 1 [] patchy 1 3) ≡ won 9 ∷ lost ∷ won 3 ∷ [])
            × (kinds (kept-page 2 xy 1 7 [] patchy 1 3) ≡ won 9 ∷ lost ∷ won 3 ∷ [])
each-change = refl , refl , refl

-- Past the end, across it, and no rows
edges : (kept-page 2 xy 0 2 [] patchy 4 3 ≡ []) × (kinds (kept-page 2 xy 0 2 [] patchy 3 3) ≡ won 3 ∷ []) × (kept-page 2 xy 0 2 [] patchy 0 0 ≡ [])
edges = refl , refl , refl

-- The request names y twice, and x was decided before.
repeated : kept-page 3 (y , x , y , tt) 0 1 ((x , true) ∷ []) patchy 0 9
         ≡ ((false , true , false , tt) , (y , false) ∷ [] , lost) ∷ ((true , true , true , tt) , (y , true) ∷ [] , won 3) ∷ []
repeated = refl

------------------------------------------------------------------------
-- 2. The page of the paths doesn't have this property. With two units instead of one the
-- positions 4 and 5 hold other rows (CA23H).

rows-of : {m : Nat} → List (Place m A) → List (Bits m)
rows-of = map fst

path-page-moves : (rows-of (page 3 xyz 1 [] (tree three) 4 2) ≡ row true false false ∷ row true false true ∷ [])
                × (rows-of (page 3 xyz 2 [] (tree three) 4 2) ≡ row true false false ∷ row true true false ∷ [])
path-page-moves = refl , refl

request-page-stays : (rows-of (slice 3 xyz 1 [] (tree three) 4 2) ≡ row true false false ∷ row true false true ∷ [])
                   × (rows-of (slice 3 xyz 2 [] (tree three) 4 2) ≡ row true false false ∷ row true false true ∷ [])
request-page-stays = refl , refl

------------------------------------------------------------------------
-- 3. Nor do the numbers among the successes. The first of four winners is the third of six
-- after one unit more. The four are still there, in order.

success-shift : (map fst (successes 3 xyz 1 [] late-win) ≡ row true false false ∷ row true false true ∷ row true true false ∷ row true true true ∷ [])
              × (map fst (successes 3 xyz 2 [] late-win) ≡ row false false false ∷ row false false true ∷ row true false false ∷ row true false true ∷ row true true false ∷ row true true true ∷ [])
success-shift = refl , refl

------------------------------------------------------------------------
-- 4. Without coverage: the request leaves y out. The page still has the same rows, but it
-- isn't a list of all completions. It reads y as false and never shows result 2.

leaves-out : Tree Nat
leaves-out = choice y (ret 1) (ret 2)

uncovered : (rows-of (slice 1 (x , tt) 0 [] leaves-out 0 9) ≡ rows-of (slice 1 (x , tt) 1 [] leaves-out 0 9))
          × (kinds (kept-page 1 (x , tt) 0 1 [] leaves-out 0 9) ≡ won 1 ∷ won 1 ∷ [])
          × (kinds (all-places 1 (x , tt) [] (ends 0 [] leaves-out)) ≡ halted ∷ halted ∷ [])
          × (kinds (all-places 1 (x , tt) [] (ends 1 [] leaves-out)) ≡ won 1 ∷ won 1 ∷ won 2 ∷ won 2 ∷ [])
uncovered = refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong: start a halted row again, with the new units only.

started-again : (m : Nat) → Keys m → Decisions → Tree A → Nat → List (Saved m A) → List (Saved m A)
started-again m ws δ t g = map λ p → fst p , again (assigned m ws δ (fst p)) (snd p)
  where
  again : _ → Path _ → Path _
  again α (r , waits _ _ _ _) = walked α g δ t
  again α p                   = p

Again-right : Set
Again-right = (f g : Nat) → seen (started-again 2 xy [] patchy g (opened 2 xy f [] patchy 0 4)) ≡ slice 2 xy (f + g) [] patchy 0 4
not-again : Again-right → ⊥
not-again h with h 1 1
... | ()

-- With nothing spent before it is right, and so it is with enough new units.
again-neighbour : (seen (started-again 2 xy [] patchy 1 (opened 2 xy 0 [] patchy 0 4)) ≡ slice 2 xy 1 [] patchy 0 4)
                × (seen (started-again 2 xy [] patchy 2 (opened 2 xy 1 [] patchy 0 4)) ≡ slice 2 xy 3 [] patchy 0 4)
again-neighbour = refl , refl

-- Wrong: go on from the waiting draw, and show only the new part of the route.
new-part : (m : Nat) → Keys m → Decisions → Nat → List (Saved m A) → List (Saved m A)
new-part m ws δ g = map λ p → fst p , part (assigned m ws δ (fst p)) (snd p)
  where
  part : _ → Path _ → Path _
  part α (r , waits ε i l t) = further α g ([] , waits ε i l t)
  part α p                   = p

New-part-right : Set
New-part-right = (f g : Nat) → seen (new-part 2 xy [] g (opened 2 xy f [] patchy 0 4)) ≡ slice 2 xy (f + g) [] patchy 0 4
not-new-part : New-part-right → ⊥
not-new-part h with h 1 1
... | ()

new-part-neighbour : (seen (new-part 2 xy [] 2 (opened 2 xy 0 [] patchy 0 4)) ≡ slice 2 xy 2 [] patchy 0 4)
                   × (kinds (seen (new-part 2 xy [] 1 (opened 2 xy 1 [] patchy 0 4))) ≡ kinds (slice 2 xy 2 [] patchy 0 4))
new-part-neighbour = refl , refl

------------------------------------------------------------------------
-- 6. A request of 64 keys, computed inside Agda: the last two rows, and past the end

wide-page : (kinds {m = 64} (kept-page 64 (wide 64 0) 1 0 [] crossing 18446744073709551614 5) ≡ halted ∷ halted ∷ [])
          × (kinds {m = 64} (kept-page 64 (wide 64 0) 1 2 [] crossing 18446744073709551614 5) ≡ won 6 ∷ won 7 ∷ [])
          × (kept-page 64 (wide 64 0) 1 2 [] crossing 18446744073709551616 5 ≡ [])
wide-page = refl , refl , refl
