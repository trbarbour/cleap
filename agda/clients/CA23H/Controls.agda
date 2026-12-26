{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23H, closed cases with results written by hand, and wrong pages refuted.
module CA23H.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (cong)
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice ; decided ; ID)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers ; covers)
open import CA20C.Order using (assignments ; by-path)
open import CA20C.Controls using (x ; y ; z ; xyz ; row ; three ; three-asks)
open import CA21G.Position using (Place ; onto ; selected)
open import CA21G.Exact using (all-places)
open import CA23H.Page
open import CA23H.Exact

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The three bits: `x`, then `y` after false and `z` after true. Eight rows on four paths.

three-covered : Covers 3 xyz [] (tree three)
three-covered = covers 3 xyz [] three three-asks

of-three : (off len : Nat) → List (Place 3 Nat)
of-three = page 3 xyz 2 [] (tree three)

-- The last row on the left of the root and the first two on its right. They are on two paths.
crossing : List (Place 3 Nat)
crossing = (row false true true , (x , false) ∷ (y , true) ∷ [] , won 1)
         ∷ (row true false false , (x , true) ∷ (z , false) ∷ [] , won 2)
         ∷ (row true true false , (x , true) ∷ (z , false) ∷ [] , won 2) ∷ []

across : of-three 3 3 ≡ crossing
across = refl

across-list : take 3 (drop 3 (all-places 3 xyz [] (ends 2 [] (tree three)))) ≡ crossing
across-list = refl

-- An empty page, inside and outside; a page that crosses the end; a page after it
empty-page : (of-three 3 0 ≡ []) × (of-three 9 0 ≡ [])
empty-page = refl , refl

past-the-end : (map fst (of-three 7 5) ≡ row true true true ∷ []) × ((of-three 8 1 ≡ []) × (of-three 100 5 ≡ []))
past-the-end = refl , refl , refl

-- With fuel for one draw, both paths are cut and each has four rows.
cut-page : page 3 xyz 1 [] (tree three) 3 2 ≡ (row false true true , (x , false) ∷ [] , halted) ∷ (row true false false , (x , true) ∷ [] , halted) ∷ []
cut-page = refl

-- `y` was decided, and `x` is requested twice. Four rows are left.
xyxz : Keys 4
xyxz = x , y , x , z , tt

preset-page : map fst (page 4 xyxz 2 ((y , true) ∷ []) (tree three) 1 2) ≡ (false , true , false , true , tt) ∷ (true , true , true , false , tt) ∷ []
preset-page = refl

------------------------------------------------------------------------
-- 2. An unused key. The tree draws `x` only, and each path has the two rows of `y`.

draw-x : Tree Nat
draw-x = choice x (ret 0) fail

unused-page : page 2 (y , x , tt) 1 [] draw-x 1 2 ≡ ((true , false , tt) , (x , false) ∷ [] , won 0) ∷ ((false , true , tt) , (x , true) ∷ [] , lost) ∷ []
unused-page = refl

------------------------------------------------------------------------
-- 3. Coverage. `y` is drawn and isn't requested: the list has each row of `x` twice, and the
-- sizes, which come from the request, know of two rows only.

uncovered : Tree Nat
uncovered = choice y (ret 0) (ret 1)

Without-coverage : Set
Without-coverage = (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree Nat) (off len : Nat) → page m ws f δ t off len ≡ take len (drop off (all-places m ws δ (ends f δ t)))

private
  how-long : List A → Nat
  how-long []       = 0
  how-long (_ ∷ xs) = suc (how-long xs)

needs-coverage : Without-coverage → ⊥
needs-coverage c with cong how-long (c 1 (x , tt) 1 [] uncovered 0 4)
... | ()

------------------------------------------------------------------------
-- 4. Wrong pages

-- The page of the table in the order of the rows
lexicographic-page : (m : Nat) → Keys m → Decisions → (off len : Nat) → List (Bits m)
lexicographic-page m ws δ off len = take len (drop off (assignments m ws δ))

-- The two orders part at the sixth row, so a page before it can't tell.
lexicographic-neighbour : lexicographic-page 3 xyz [] 3 2 ≡ map fst (of-three 3 2)
lexicographic-neighbour = refl

not-lexicographic : lexicographic-page 3 xyz [] 3 3 ≡ map fst (of-three 3 3) → ⊥
not-lexicographic ()

-- The true side of a crossed split is read from the offset of the whole page, not from its start.
stale  : (len m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → (off : Nat) → List (Place m A)
staleC : Maybe Bool → (len m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → List Nat → (off : Nat) → List (Place m A)
stale zero      m ws f δ t              ss off = []
stale (suc len) m ws f δ (ret v)        ss off = at-end (suc len) m ws δ (won v) ss off
stale (suc len) m ws f δ fail           ss off = at-end (suc len) m ws δ lost ss off
stale (suc len) m ws f δ (choice i l r) ss off = staleC (decided i δ) (suc len) m ws f δ i l r ss off
staleC (just false) len m ws f       δ i l r ss       off = stale len m ws f δ l ss off
staleC (just true)  len m ws f       δ i l r ss       off = stale len m ws f δ r ss off
staleC nothing      len m ws zero    δ i l r ss       off = at-end len m ws δ halted ss off
staleC nothing      len m ws (suc f) δ i l r []       off = []
staleC nothing      len m ws (suc f) δ i l r (s ∷ ss) off = side (off < s)
  where
  side : Bool → List _
  side true  = map (onto i false) (stale len m ws f ((i , false) ∷ δ) l ss off) ++ map (onto i true) (stale (len - (s - off)) m ws f ((i , true) ∷ δ) r ss off)
  side false = map (onto i true) (stale len m ws f ((i , true) ∷ δ) r ss (off - s))

stale-page : (m : Nat) → Keys m → Nat → Decisions → Tree A → (off len : Nat) → List (Place m A)
stale-page m ws f δ t off len = stale len m ws f δ t (halves (need m δ ws)) off

-- A page on one side of the root, or from the very start, is right.
stale-neighbour : (stale-page 3 xyz 2 [] (tree three) 4 2 ≡ of-three 4 2) × (stale-page 3 xyz 2 [] (tree three) 0 8 ≡ of-three 0 8)
stale-neighbour = refl , refl

not-stale : stale-page 3 xyz 2 [] (tree three) 3 2 ≡ of-three 3 2 → ⊥
not-stale ()

------------------------------------------------------------------------
-- 5. The theorems, used

-- The three pages of a table that is read three rows at a time
in-pages : of-three 0 8 ≡ of-three 0 3 ++ of-three 3 5
in-pages = pages-join 3 xyz 2 [] (tree three) three-covered 0 3 5

one-at-a-time : (off len : Nat) → of-three off len ≡ one-by-one (selected 3 xyz 2 [] (tree three)) off len
one-at-a-time = page-selects 3 xyz 2 [] (tree three) three-covered

in-the-table : map fst (of-three 3 3) ≡ take 3 (drop 3 (by-path 3 xyz [] (ends 2 [] (tree three))))
in-the-table = page-rows 3 xyz 2 [] (tree three) three-covered 3 3
