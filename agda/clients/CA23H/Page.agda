{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23H, the part that runs: a page of CA20C's path order, that is `len` rows from the
-- position `off` on. One pass over the tree: a side that lies before the page is stepped
-- over, a side after it is never entered, and rows are made only for the page. The keys are
-- counted once, at the root: each paid split and each open key of a row halves the block, so
-- the sizes are a list whose head is the size of the false side. No proof is here.
module CA23H.Page where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need)
open import CA20C.Ends using (Kind ; won ; lost ; halted)
open import CA21G.Position using (Place ; onto)

private variable
  A : Set

-- 2^(k-1), ..., 2, 1
grown : List Nat → List Nat
grown []       = 1 ∷ []
grown (s ∷ ss) = s * 2 ∷ s ∷ ss

halves : Nat → List Nat
halves zero    = []
halves (suc k) = grown (halves k)

------------------------------------------------------------------------
-- 1. Within one path. The length comes first: with none left, nothing is looked at.

rows    : (len m : Nat) → Decisions → Keys m → List Nat → (off : Nat) → List (Bits m)
rowsC   : Maybe Bool → (len m : Nat) → Decisions → ID → Keys m → List Nat → (off : Nat) → List (Bits (suc m))
rows-in : Bool → (len m : Nat) → Decisions → ID → Keys m → (s : Nat) → List Nat → (off : Nat) → List (Bits (suc m))
rows zero      m       δ ws       ss off     = []
rows (suc len) zero    δ _        ss zero    = tt ∷ []
rows (suc len) zero    δ _        ss (suc _) = []
rows (suc len) (suc m) δ (i , is) ss off     = rowsC (decided i δ) (suc len) m δ i is ss off
rowsC (just b) len m δ i is ss       off = map (b ,_) (rows len m δ is ss off)
rowsC nothing  len m δ i is []       off = []
rowsC nothing  len m δ i is (s ∷ ss) off = rows-in (off < s) len m δ i is s ss off
rows-in true  len m δ i is s ss off = map (false ,_) (rows len m ((i , false) ∷ δ) is ss off)
                                   ++ map (true ,_) (rows (len - (s - off)) m ((i , true) ∷ δ) is ss 0)
rows-in false len m δ i is s ss off = map (true ,_) (rows len m ((i , true) ∷ δ) is ss (off - s))

------------------------------------------------------------------------
-- 2. Down the tree, in the same way. An empty list of sizes at a paid split means that the
-- request does not cover the tree.

places    : (len m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → (off : Nat) → List (Place m A)
placesC   : Maybe Bool → (len m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → List Nat → (off : Nat) → List (Place m A)
places-in : Bool → (len m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (s : Nat) → List Nat → (off : Nat) → List (Place m A)
at-end    : (len m : Nat) → Keys m → Decisions → Kind A → List Nat → (off : Nat) → List (Place m A)
at-end len m ws δ e ss off = map (_, ([] , e)) (rows len m δ ws ss off)
places zero      m ws f δ t              ss off = []
places (suc len) m ws f δ (ret v)        ss off = at-end (suc len) m ws δ (won v) ss off
places (suc len) m ws f δ fail           ss off = at-end (suc len) m ws δ lost ss off
places (suc len) m ws f δ (choice i l r) ss off = placesC (decided i δ) (suc len) m ws f δ i l r ss off
placesC (just false) len m ws f       δ i l r ss       off = places len m ws f δ l ss off
placesC (just true)  len m ws f       δ i l r ss       off = places len m ws f δ r ss off
placesC nothing      len m ws zero    δ i l r ss       off = at-end len m ws δ halted ss off
placesC nothing      len m ws (suc f) δ i l r []       off = []
placesC nothing      len m ws (suc f) δ i l r (s ∷ ss) off = places-in (off < s) len m ws f δ i l r s ss off
places-in true  len m ws f δ i l r s ss off = map (onto i false) (places len m ws f ((i , false) ∷ δ) l ss off)
                                           ++ map (onto i true) (places (len - (s - off)) m ws f ((i , true) ∷ δ) r ss 0)
places-in false len m ws f δ i l r s ss off = map (onto i true) (places len m ws f ((i , true) ∷ δ) r ss (off - s))

-- What a caller has. A page past the end is empty, and one that crosses it is short.
page : (m : Nat) → Keys m → Nat → Decisions → Tree A → (off len : Nat) → List (Place m A)
page m ws f δ t off len = places len m ws f δ t (halves (need m δ ws)) off
