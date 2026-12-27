{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27M, a priced record made within a room for its entries. Each entry takes a place, and
-- when there is none for the next one the making stops there. What was made till then isn't
-- handed out. The room that a finished record leaves over goes back to whoever gave it.
module CA27M.Room where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA20L.Priced using (Priced ; priced ; rows ; beside ; gather ; gatherC)

private variable
  B X : Set

data Filled (X : Set) : Set where
  full : Filled X
  fits : (left : Nat) → Priced X → Filled X

put : Nat → Priced X → Filled X
put zero       r = full
put (suc room) r = fits room r

add : Priced X → Filled X → Filled X
add r full          = full
add r (fits left s) = fits left (beside r s)

module _ (f : Decisions → B → X) where

  -- As `gather`, with the room in the hand
  fill     : Nat → Nat → Nat → Decisions → Decisions → Tree B → Filled X
  fillC    : Maybe Bool → Nat → Nat → Nat → Decisions → Decisions → ID → Tree B → Tree B → Filled X
  then-fill : Filled X → Nat → Nat → Decisions → Decisions → Tree B → Filled X
  fill room n k own δ (ret b)        = put room (priced ((k , f own b) ∷ []) k)
  fill room n k own δ (choice i l r) = fillC (decided i δ) room n k own δ i l r
  fill room n k own δ fail           = fits room (priced [] k)
  fillC (just false) room n       k own δ i l r = fill room n k own δ l
  fillC (just true)  room n       k own δ i l r = fill room n k own δ r
  fillC nothing      room zero    k own δ i l r = fits room (priced [] (suc k))
  fillC nothing      room (suc n) k own δ i l r = then-fill (fill room n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r
  then-fill full          n k own δ t = full
  then-fill (fits left s) n k own δ t = add s (fill left n k own δ t)

------------------------------------------------------------------------
-- It is the whole record if there are places enough, and else nothing.

-- The places that are left when each entry has taken one
places-after : List X → Nat → Maybe Nat
places-after []       room       = just room
places-after (_ ∷ xs) zero       = nothing
places-after (_ ∷ xs) (suc room) = places-after xs room

if-left : Maybe Nat → Priced X → Filled X
if-left (just left) r = fits left r
if-left nothing     r = full

limited : Nat → Priced X → Filled X
limited room r = if-left (places-after (rows r) room) r

private
  go-on : Maybe Nat → List X → Maybe Nat
  go-on (just left) ys = places-after ys left
  go-on nothing     ys = nothing

  places-++ : (xs ys : List X) (room : Nat) → places-after (xs ++ ys) room ≡ go-on (places-after xs room) ys
  places-++ []       ys room       = refl
  places-++ (_ ∷ xs) ys zero       = refl
  places-++ (_ ∷ xs) ys (suc room) = places-++ xs ys room

  -- One record after the other in one room
  add-limited : (r s : Priced X) (m : Maybe Nat) → add r (if-left m s) ≡ if-left m (beside r s)
  add-limited r s (just _) = refl
  add-limited r s nothing  = refl

module _ (f : Decisions → B → X) where

  private
    after-left : (r s : Priced X) (m : Maybe Nat) (n k : Nat) (own δ : Decisions) (t : Tree B) → ((room : Nat) → fill f room n k own δ t ≡ limited room s)
               → then-fill f (if-left m r) n k own δ t ≡ if-left (go-on m (rows s)) (beside r s)
    after-left r s (just left) n k own δ t e = trans (cong (add r) (e left)) (add-limited r s (places-after (rows s) left))
    after-left r s nothing     n k own δ t e = refl

  fill-right  : (room n k : Nat) (own δ : Decisions) (t : Tree B) → fill f room n k own δ t ≡ limited room (gather f n k own δ t)
  fill-rightC : (d : Maybe Bool) (room n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B) → fillC f d room n k own δ i l r ≡ limited room (gatherC f d n k own δ i l r)
  fill-right zero       n k own δ (ret b)        = refl
  fill-right (suc room) n k own δ (ret b)        = refl
  fill-right room       n k own δ (choice i l r) = fill-rightC (decided i δ) room n k own δ i l r
  fill-right room       n k own δ fail           = refl
  fill-rightC (just false) room n       k own δ i l r = fill-right room n k own δ l
  fill-rightC (just true)  room n       k own δ i l r = fill-right room n k own δ r
  fill-rightC nothing      room zero    k own δ i l r = refl
  fill-rightC nothing      room (suc n) k own δ i l r = trans (cong (λ F → then-fill f F n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r) (fill-right room n (suc k) _ _ l))
    (trans (after-left L R (places-after (rows L) room) n (suc k) _ _ r (λ room → fill-right room n (suc k) _ _ r)) (cong (λ m → if-left m (beside L R)) (sym (places-++ (rows L) (rows R) room))))
    where
    L = gather f n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l
    R = gather f n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- What a finished record takes, and what is left, are the room.

private
  up : (a b : Nat) → a ≤ b → a ≤ suc b
  up zero    b       p = tt
  up (suc a) (suc b) p = up a b p

  left-less : (xs : List X) (room left : Nat) → places-after xs room ≡ just left → left ≤ room
  left-less []       room       left e = same (cong or-zero e)
    where
    or-zero : Maybe Nat → Nat
    or-zero (just a) = a
    or-zero nothing  = 0
    same : {a b : Nat} → a ≡ b → b ≤ a
    same {a} refl = ≤-refl a
  left-less (_ ∷ xs) zero       left ()
  left-less (_ ∷ xs) (suc room) left e = up left room (left-less xs room left e)

taken-and-left : (left room : Nat) → left ≤ room → (room - left) + left ≡ room
taken-and-left zero       zero       p = refl
taken-and-left zero       (suc room) p = cong suc (taken-and-left zero room tt)
taken-and-left (suc left) (suc room) p = trans (+-suc (room - left) left) (cong suc (taken-and-left left room p))
  where
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

-- What it means that a record fits
Fits-in : Nat → Priced X → Filled X → Set
Fits-in room whole full          = places-after (rows whole) room ≡ nothing
Fits-in room whole (fits left r) = (r ≡ whole) × ((room - left) + left ≡ room)

limited-fits : (room : Nat) (whole : Priced X) → Fits-in room whole (limited room whole)
limited-fits room whole = by (places-after (rows whole) room) refl
  where
  by : (m : Maybe Nat) → places-after (rows whole) room ≡ m → Fits-in room whole (if-left m whole)
  by (just left) e = refl , taken-and-left left room (left-less (rows whole) room left e)
  by nothing     e = e
