{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C, closed cases, each computed by Agda: a key that comes twice, two sides that
-- decide the same key differently, decisions that were there before, the order of the line,
-- the three outcomes at small budgets, and the bits that both lookups read.
module CA32C.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; find; Outcome)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19G.Index using (Index; none; insert)
open import CA20F.Support using (support)
open import CA30C.Path using (bits; follow)
open import CA30Q.Controls using (unnamed)
open import CA31C.Controls using (the-route; opposite)
import CA31C.Look as Before
open import CA32C.Cost
open import CA32C.Look using (Outcome; a-path; none; stopped; outcome-of; look)
open import CA32C.Indexed as Indexed using (Says; Come; to-path; past; Place; place; path; none; stopped; known)

------------------------------------------------------------------------
-- 1. Small trees, with a guide that always takes the right side

a b c : ID
a = false ∷ []
b = true ∷ false ∷ []
c = true ∷ true ∷ []

right-side : Assignment
right-side _ = true

end : Tree Nat
end = ret 0

-- What a hunt says: the bits of a, b and c on the path, and the probes that it needed
data Seen : Set where
  the-path  : Maybe Bool → Maybe Bool → Maybe Bool → Nat → Seen
  no-path   : Nat → Seen
  not-ended : Seen

private
  less : Nat → Nat → Nat
  less x       zero    = x
  less zero    (suc y) = zero
  less (suc x) (suc y) = less x y

seen : Nat → Says → Seen
seen n (path t l) = the-path (known a t) (known b t) (known c t) (less n l)
seen n (none l)   = no-path (less n l)
seen n stopped    = not-ended

-- With these decisions before, and this many open keys
hunted : Nat → Decisions → Tree Nat → Nat → Seen
hunted n δ T p = seen n (Indexed.hunt right-side n (place (bits δ) T p ∷ []))

-- A KEY THAT COMES TWICE. The second time it is decided, and nothing joins the line. Three
-- choices are passed for two open keys.
twice : Tree Nat
twice = choice a end (choice a end (choice b end end))

comes-twice : (hunted 1 [] twice 2 ≡ the-path (just true) (just true) nothing 1) × (passes right-side none twice 2 ≡ 3)
comes-twice = refl , refl

-- TWO SIDES THAT DECIDE `b` DIFFERENTLY. The first probe takes b to the right, below the
-- right side of a. The only path is below the left side of a, with b to the left. So the left
-- side of a must not know what the first probe decided.
apart : Tree Nat
apart = choice a (choice b (choice c end end) end) (choice b end end)

-- a and b to the right come first. Then a to the left (the outer other side) comes before b.
kept-apart : (hunted 3 [] apart 3 ≡ not-ended) × (hunted 4 [] apart 3 ≡ the-path (just false) (just false) (just true) 4)
kept-apart = refl , refl

-- The line after the first probe: the outer other side is first, each with its own index.
line-after : Indexed.probe right-side none apart 3
           ≡ past (place (insert a false none) (choice b (choice c end end) end) 2 ∷ place (insert b false (insert a true none)) end 1 ∷ [])
line-after = refl

-- DECISIONS THAT WERE THERE BEFORE. After a to the left the first probe is on the other
-- side. If a key was decided twice, the newest decision counts, as in the list.
before : (hunted 1 ((a , false) ∷ []) apart 2 ≡ not-ended) × (hunted 2 ((a , false) ∷ []) apart 2 ≡ the-path (just false) (just false) (just true) 2)
       × (hunted 2 ((a , false) ∷ (a , true) ∷ []) apart 2 ≡ the-path (just false) (just false) (just true) 2)
       × (hunted 9 ((a , true) ∷ (a , false) ∷ []) apart 2 ≡ no-path 2)
before = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. A wrong hunt, that hands the index of a probe on to the parts that the probe left. So it
-- keeps one index, as a program that changes it in place would.

module Shared (g : Assignment) where

  onto : Index Bool → List (Place Nat) → List (Place Nat)
  onto t []                  = []
  onto t (place _ T p ∷ os) = place t T p ∷ onto t os

  -- The index at the end of a probe
  last-of : Index Bool → Tree Nat → Nat → Index Bool
  last-by : Maybe Bool → Index Bool → ID → Tree Nat → Tree Nat → Nat → Index Bool
  last-to : Bool → Index Bool → ID → Tree Nat → Tree Nat → Nat → Index Bool
  last-of t T              zero    = t
  last-of t (ret _)        (suc m) = t
  last-of t fail           (suc m) = t
  last-of t (choice i l r) (suc m) = last-by (known i t) t i l r m
  last-by (just false) t i l r m = last-of t l (suc m)
  last-by (just true)  t i l r m = last-of t r (suc m)
  last-by nothing      t i l r m = last-to (g i) t i l r m
  last-to false t i l r m = last-of (insert i false t) l m
  last-to true  t i l r m = last-of (insert i true t) r m

  shared : Nat → List (Place Nat) → Says
  then   : Nat → List (Place Nat) → Index Bool → Come Nat → Says
  shared n       []                 = none n
  shared zero    (_ ∷ _)            = stopped
  shared (suc n) (place t T p ∷ os) = then n os (last-of t T p) (Indexed.probe g t T p)
  then n os _ (to-path t) = path t n
  then n os u (past left) = shared n (os ++ onto u left)

one-index : Nat → Tree Nat → Nat → Seen
one-index n T p = seen n (Shared.shared right-side n (place none T p ∷ []))

-- It says that there is no path, and there is one.
loses-the-path : (one-index 4 apart 3 ≡ no-path 3) × (hunted 4 [] apart 3 ≡ the-path (just false) (just false) (just true) 4)
loses-the-path = refl , refl

------------------------------------------------------------------------
-- 3. The guards of CA31C's controls. The three outcomes at every small budget, and beside
-- them those of CA31C's hunt.

says old-says : Nat → Route → Outcome
says n plain               = none n
says n (hints-for t P)     = outcome-of (look right-side t P (support P) refl [] n)
old-says n plain           = none n
old-says n (hints-for t P) = outcome-of (Before.look 0 right-side t P (support P) refl [] n)

outcomes : (says 0 (the-route unnamed) ≡ stopped) × (says 1 (the-route unnamed) ≡ stopped) × (says 2 (the-route unnamed) ≡ a-path 0) × (says 3 (the-route unnamed) ≡ a-path 1)
         × (says 3 (the-route (opposite 2)) ≡ stopped) × (says 4 (the-route (opposite 2)) ≡ none 0) × (says 5 (the-route (opposite 2)) ≡ none 1)
outcomes = refl , refl , refl , refl , refl , refl , refl

old-outcomes : (old-says 1 (the-route unnamed) ≡ stopped) × (old-says 3 (the-route unnamed) ≡ a-path 1)
             × (old-says 3 (the-route (opposite 2)) ≡ stopped) × (old-says 5 (the-route (opposite 2)) ≡ none 1)
old-outcomes = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. The bits that are read in one probe, on a line of `n` choices whose keys share a long
-- beginning: the key of choice k has n bits, and only bit k is to the left.

line-key : Nat → Nat → ID
line-key zero    _       = []
line-key (suc n) zero    = false ∷ line-key n n
line-key (suc n) (suc k) = true ∷ line-key n k

line-tree : Nat → Nat → Tree Nat
line-tree n zero    = end
line-tree n (suc k) = choice (line-key n k) end (line-tree n k)

line-reads : Nat → (Nat × Nat) × Nat
line-reads n = (list-spent right-side [] (line-tree n n) (suc n) , spent right-side none (line-tree n n) (suc n)) , passes right-side none (line-tree n n) (suc n)

-- For a short line the list reads less. For 32 choices it reads twice as much as the index.
-- Twice the line is about eight times the bits for the list, and four times for the index.
short-line : (line-reads 2 ≡ ((1 , 9) , 2)) × (line-reads 8 ≡ ((84 , 156) , 8))
short-line = refl , refl

long-line : (line-reads 16 ≡ ((680 , 632) , 16)) × (line-reads 32 ≡ ((5456 , 2544) , 32))
long-line = refl , refl
