{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24Q, the part that runs: where the rows of a page go when the search gets `g` more
-- units of fuel. One pass over the tree goes down each old path once, for all rows of the page
-- that it holds. The rows of a finished end keep their numbers. Each row of a halted end is
-- followed on its own, from the place where the end was halted. No proof is here.
module CA24Q.Refine where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map ; flip)
open import CA18D.Word using (need)
open import CA20C.Ends using (Kind ; won ; lost)
open import CA20C.Assign using (assigned ; fateC)
open import CA21G.Position using (Place ; onto ; block ; place-at ; only-if)
open import CA23E.Carry using (carry ; renumber)
open import CA23H.Exact using (one-by-one)
open import CA23H.Page using (rows ; halves)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. A row with its new position, its new route and its new end

Moved : Nat → Set → Set
Moved m A = Nat × Place m A

-- The page `len` and `off` of one path's rows, by CA23H
own-rows : (len m : Nat) → Keys m → Decisions → (off : Nat) → List (Bits m)
own-rows len m ws δ off = rows len m δ ws (halves (need m δ ws)) off

numbered : {X : Set} → Nat → List X → List (Nat × X)
numbered k []       = []
numbered k (x ∷ xs) = (k , x) ∷ numbered (suc k) xs

ended : {m : Nat} → Kind A → Nat × Bits m → Moved m A
ended e (k , ρ) = k , ρ , [] , e

-- Below a halted draw, with the new units
follow-on : (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Bits m → Moved m A
follow-on m ws g δ i l r ρ = renumber m ws g δ i l r ρ , ρ , fateC (assigned m ws δ ρ) nothing g δ i l r

side-false side-true : {m : Nat} → ID → Nat → Moved m A → Moved m A
side-false i s (k , p) = k , onto i false p
side-true  i s (k , p) = s + k , onto i true p

------------------------------------------------------------------------
-- 2. The page, end by end

moved    : (len m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off : Nat) → List (Moved m A)
movedC   : Maybe Bool → (len m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → (off : Nat) → List (Moved m A)
moved-in : Bool → (len m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → (size off : Nat) → List (Moved m A)
moved zero      m ws f g δ t              off = []
moved (suc len) m ws f g δ (ret v)        off = map (ended (won v)) (numbered off (own-rows (suc len) m ws δ off))
moved (suc len) m ws f g δ fail           off = map (ended lost) (numbered off (own-rows (suc len) m ws δ off))
moved (suc len) m ws f g δ (choice i l r) off = movedC (decided i δ) (suc len) m ws f g δ i l r off
movedC (just false) len m ws f       g δ i l r off = moved len m ws f g δ l off
movedC (just true)  len m ws f       g δ i l r off = moved len m ws f g δ r off
movedC nothing      len m ws zero    g δ i l r off = map (follow-on m ws g δ i l r) (own-rows len m ws δ off)
movedC nothing      len m ws (suc f) g δ i l r off = moved-in (off < block m ((i , false) ∷ δ) ws) len m ws f g δ i l r (block m ((i , false) ∷ δ) ws) off
moved-in true  len m ws f g δ i l r s off = map (side-false i s) (moved len m ws f g ((i , false) ∷ δ) l off)
                                         ++ map (side-true i s) (moved (len - (s - off)) m ws f g ((i , true) ∷ δ) r 0)
moved-in false len m ws f g δ i l r s off = map (side-true i s) (moved len m ws f g ((i , true) ∷ δ) r (off - s))

-- What a caller has. A page past the end is empty, and one that crosses it is short.
refined : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List (Moved m A)
refined m ws f g δ t off len = moved len m ws f g δ t off

-- The same, one row after the other: CA23E's `carry`, then CA21G's place there
with-place : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Moved m A
with-place m ws f δ t j = j , place-at m ws f δ t j

carried-place : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Moved m A
carried-place m ws f g δ t k = with-place m ws (f + g) δ t (carry m ws f g δ t k)

row-by-row : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List (Moved m A)
row-by-row m ws f g δ t = one-by-one (λ k → only-if (k < block m δ ws) (carried-place m ws f g δ t k))

------------------------------------------------------------------------
-- 3. Whether a page can begin or end at a number: it isn't inside a halted end.

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc _) = false

clean    : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Bool
cleanC   : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat → Bool
clean-in : Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (size c : Nat) → Bool
clean m ws f δ (ret _)        c = true
clean m ws f δ fail           c = true
clean m ws f δ (choice i l r) c = cleanC (decided i δ) m ws f δ i l r c
cleanC (just false) m ws f       δ i l r c = clean m ws f δ l c
cleanC (just true)  m ws f       δ i l r c = clean m ws f δ r c
cleanC nothing      m ws zero    δ i l r c = is-zero c || flip (c < block m δ ws)
cleanC nothing      m ws (suc f) δ i l r c = clean-in (c < block m ((i , false) ∷ δ) ws) m ws f δ i l r (block m ((i , false) ∷ δ) ws) c
clean-in true  m ws f δ i l r s c = clean m ws f ((i , false) ∷ δ) l c
clean-in false m ws f δ i l r s c = clean m ws f ((i , true) ∷ δ) r (c - s)

inside : (off len k : Nat) → Bool
inside off len k = flip (k < off) && (k < (off + len))

keeps-interval : (m : Nat) → Keys m → Nat → Decisions → Tree A → (off len : Nat) → Bool
keeps-interval m ws f δ t off len = clean m ws f δ t off && clean m ws f δ t (off + len)
