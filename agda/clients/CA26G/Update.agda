{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26G, the part that runs: which rows of CA24L's table get another end when the search
-- has `g` more units of fuel. What is kept between two amounts of fuel is the list of paths that
-- ran out, each with the draw that it stopped at. Finished parts of the tree aren't in it, so
-- they aren't looked at again. Each new end is then turned into the numbers of its rows in the
-- order of the request. No table is made. No proof is here.
module CA26G.Update where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (each)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; map ; select)
open import CA18D.Word using (need)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; endsC)
open import CA21G.Position using (Place)
open import CA22G.Success using (top ; rest)
open import CA23H.Page using (halves)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The paths that ran out of fuel, in the order of the paths

record Stop (A : Set) : Set where
  constructor stop
  field
    route      : Route
    given      : Decisions            -- all decisions at the draw, the earlier ones included
    key        : ID                   -- the open key that couldn't be paid
    left right : Tree A
open Stop public

deeper : ID → Bool → Stop A → Stop A
deeper i b (stop r ε j l r′) = stop ((i , b) ∷ r) ε j l r′

stops  : Nat → Decisions → Tree A → List (Stop A)
stopsC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List (Stop A)
stops f δ (ret v)        = []
stops f δ fail           = []
stops f δ (choice i l r) = stopsC (decided i δ) f δ i l r
stopsC (just false) f       δ i l r = stops f δ l
stopsC (just true)  f       δ i l r = stops f δ r
stopsC nothing      zero    δ i l r = stop [] δ i l r ∷ []
stopsC nothing      (suc f) δ i l r = map (deeper i false) (stops f ((i , false) ∷ δ) l) ++ map (deeper i true) (stops f ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- 2. Going on with `g` units

behind : Route → End A → End A
behind r (r′ , k) = r ++ r′ , k

-- The new ends of the kinds that are wanted
new-ends : (Kind A → Bool) → Nat → List (Stop A) → List (End A)
new-ends want g ss = each ss λ s → map (behind (route s)) (select (λ e → want (snd e)) (endsC nothing g (given s) (key s) (left s) (right s)))

below : Route → Stop A → Stop A
below r (stop r′ ε j l r″) = stop (r ++ r′) ε j l r″

-- What is kept for the next time
further : Nat → List (Stop A) → List (Stop A)
further g ss = each ss λ s → map (below (route s)) (stopsC nothing g (given s) (key s) (left s) (right s))

settled : Kind A → Bool
settled (won _) = true
settled lost    = true
settled halted  = false

out-of-fuel : Kind A → Bool
out-of-fuel (won _) = false
out-of-fuel lost    = false
out-of-fuel halted  = true

------------------------------------------------------------------------
-- 3. The numbers of a path's rows in the table of the request. `δ` is what was decided before
-- the search, `ε` also what the path drew. The list `ss` holds the powers of two for the open
-- keys of the request.

spots  : (m : Nat) → Keys m → List Nat → Decisions → Decisions → List Nat
spotsC : (old now : Maybe Bool) → (m : Nat) → ID → Keys m → List Nat → Decisions → Decisions → List Nat
spots zero    _        ss δ ε = 0 ∷ []
spots (suc m) (i , is) ss δ ε = spotsC (decided i δ) (decided i ε) m i is ss δ ε
spotsC (just _) now          m i is ss δ ε = spots m is ss δ ε
spotsC nothing  (just false) m i is ss δ ε = spots m is (rest ss) ((i , false) ∷ δ) ε
spotsC nothing  (just true)  m i is ss δ ε = map (top ss +_) (spots m is (rest ss) ((i , true) ∷ δ) ε)
spotsC nothing  nothing      m i is ss δ ε = spots m is (rest ss) ((i , false) ∷ δ) ((i , false) ∷ ε)
                                          ++ map (top ss +_) (spots m is (rest ss) ((i , true) ∷ δ) ((i , true) ∷ ε))

------------------------------------------------------------------------
-- 4. What a caller uses. A change is the number of a row and its new end. The changes come in
-- the order of the paths, and for one path in the order of the request.

Change : Set → Set
Change A = Nat × End A

at-rows : (m : Nat) → Keys m → Decisions → List Nat → List (End A) → List (Change A)
at-rows m ws δ ss es = each es λ e → map (_, e) (spots m ws ss δ (follow δ (fst e)))

changes : (Kind A → Bool) → (m : Nat) → Keys m → Decisions → Nat → List (Stop A) → List (Change A)
changes want m ws δ g ss = at-rows m ws δ (halves (need m δ ws)) (new-ends want g ss)

-- The rows that were halted and are won or lost now
updates : (m : Nat) → Keys m → Decisions → Nat → List (Stop A) → List (Change A)
updates = changes settled

-- The rows that are halted again, with their longer routes
longer : (m : Nat) → Keys m → Decisions → Nat → List (Stop A) → List (Change A)
longer = changes out-of-fuel

------------------------------------------------------------------------
-- 5. Putting changes into the old table, whose first row has the number `k`

search-for : List (Change A) → Nat → Maybe (End A)
search-for []             k = nothing
search-for ((j , e) ∷ us) k = pick (j == k)
  where
  pick : Bool → Maybe (End _)
  pick true  = just e
  pick false = search-for us k

or-old : Maybe (End A) → End A → End A
or-old (just e) old = e
or-old nothing  old = old

patched : {m : Nat} → List (Change A) → Nat → List (Place m A) → List (Place m A)
patched us k []             = []
patched us k ((ρ , e) ∷ ps) = (ρ , or-old (search-for us k) e) ∷ patched us (suc k) ps
