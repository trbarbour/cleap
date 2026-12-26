{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22H, the part that runs: the requested keys that are still open, as a binary tree
-- over the digits of the keys, with their number at the root. To decide a key follows the
-- digits of that key once. The index is a value, so the two sides of a split each go on from
-- the same one. No proof is here.
module CA22H.Index where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys)
open import CA20C.Ends using (Kind ; won ; lost ; halted)

private variable
  A : Set

-- Is the key that ends here open? How many are open here and below? What follows for the
-- digits `false` and `true`?
data Index : Set where
  none : Index
  node : (here : Bool) (count : Nat) (l r : Index) → Index

count : Index → Nat
count none           = 0
count (node _ n _ _) = n

joined : Bool → Index → Index → Index
joined true  l r = node true (suc (count l + count r)) l r
joined false l r = node false (count l + count r) l r

-- The key becomes open or closed. Only the nodes on its way are made anew.
fresh : ID → Bool → Index
fresh i           false = none
fresh []          true  = joined true none none
fresh (false ∷ i) true  = joined false (fresh i true) none
fresh (true ∷ i)  true  = joined false none (fresh i true)

put : ID → Bool → Index → Index
put i           b none           = fresh i b
put []          b (node _ _ l r) = joined b l r
put (false ∷ i) b (node h _ l r) = joined h (put i b l) r
put (true ∷ i)  b (node h _ l r) = joined h l (put i b r)

name : (m : Nat) → Keys m → Index → Index
name zero    _        t = t
name (suc m) (i , is) t = put i true (name m is t)

close : Decisions → Index → Index
close []            t = t
close ((i , _) ∷ δ) t = put i false (close δ t)

-- The request, less what was decided before
start : (m : Nat) → Keys m → Decisions → Index
start m ws δ = close δ (name m ws none)

------------------------------------------------------------------------
-- Down a tree: how each path ends, and how many requested keys it leaves open. The index is
-- updated once for each paid split.

left-open  : Nat → Decisions → Index → Tree A → List (Kind A × Nat)
left-openC : Maybe Bool → Nat → Decisions → Index → ID → Tree A → Tree A → List (Kind A × Nat)
both-sides : Nat → Decisions → Index → ID → Tree A → Tree A → List (Kind A × Nat)
left-open f δ t (ret v)        = (won v , count t) ∷ []
left-open f δ t fail           = (lost , count t) ∷ []
left-open f δ t (choice i l r) = left-openC (decided i δ) f δ t i l r
left-openC (just false) f       δ t i l r = left-open f δ t l
left-openC (just true)  f       δ t i l r = left-open f δ t r
left-openC nothing      zero    δ t i l r = (halted , count t) ∷ []
left-openC nothing      (suc f) δ t i l r = both-sides f δ (put i false t) i l r
both-sides f δ t i l r = left-open f ((i , false) ∷ δ) t l ++ left-open f ((i , true) ∷ δ) t r
