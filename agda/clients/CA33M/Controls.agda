{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33M, small cases with the plans and all that is said written by hand. The search is that of
-- CA27I.Controls: 18 transitions, with answers after 6, 8, 15 and 17 of them. Its text is at 8, so 10 are
-- left, and no page may make more than 4.
module CA33M.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted; Status)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (answered; there)
open import CA27I.Controls using (wide; text)
open import CA29K.Controls using (ok; remade; makes; in-place)
open import CA29K.Room using (Line)
open import CA32M.Controls using (module Declines; module Keeps; with-credit; declined)
open import CA32M.Moving
open import CA33M.Planning
open import Saved.Controls using (the-deep)

-- With so much credit and so many commands for pages, and otherwise with enough.
with-pages : (credit pages : Nat) → Budget
with-pages C n = budget C 99 999 200 1 (suc (suc n))

at-desk keeping : Store → Budget → List Request → List (Line wide)
at-desk h b rs = Declines.at-desk b (going-on wide 60 the-deep h (text 8) rs)
keeping h b rs = Keeps.at-desk b (going-on wide 60 the-deep h (text 8) rs)

-- The text is opened and replayed, and then these lines come.
begun : List (Line wide) → List (Line wide)
begun ls = in-place 0 8 ∷ remade 8 (ok there) ∷ ls

makes-to : (new : Nat) → List Nat → (number : Nat) → Status → Line wide
makes-to n vs T st = makes n (ok (answered vs T st))

------------------------------------------------------------------------
-- The plans

-- Nothing left, one page, a page's length twice, one transition more than that, and all.
nothing-to-do : planned 8 0 4 (with-credit 0) ≡ nothing-left
nothing-to-do = refl
one-page : (lengths 4 4 ≡ 4 ∷ []) × (least 8 4 4 ≡ needs 16 3 4)
one-page = refl , refl
a-multiple : (lengths 8 4 ≡ 4 ∷ 4 ∷ []) × (least 8 8 4 ≡ needs 20 4 8)
a-multiple = refl , refl
one-beyond : (lengths 9 4 ≡ 1 ∷ 4 ∷ 4 ∷ []) × (least 8 9 4 ≡ needs 21 5 9)
one-beyond = refl , refl
to-the-end : (lengths 10 4 ≡ 2 ∷ 4 ∷ 4 ∷ []) × (least 8 10 4 ≡ needs 22 5 10)
to-the-end = refl , refl
-- A page that is as long as the way needs only the number of the text.
in-one : least 8 10 10 ≡ needs 16 3 10
in-one = refl

-- One less of each.
short-credit : planned 8 10 4 (with-pages 21 3) ≡ short-of (needs 22 5 10)
short-credit = refl
short-commands : planned 8 10 4 (with-pages 22 2) ≡ short-of (needs 22 5 10)
short-commands = refl
short-work : planned 8 10 4 (budget 22 9 999 200 1 5) ≡ short-of (needs 22 5 10)
short-work = refl
no-pages : planned 8 10 0 (with-credit 99) ≡ no-length
no-pages = refl

-- Without a known end: what the credit, the commands and the new transitions allow, and nothing if the
-- first page would be declined.
how-far : (most 8 4 (with-pages 22 9) ≡ 10) × ((most 8 4 (with-pages 99 2) ≡ 8) × ((most 8 4 (budget 99 7 999 200 1 9) ≡ 7) × (most 8 4 (with-pages 15 9) ≡ 0)))
how-far = refl , (refl , (refl , refl))

------------------------------------------------------------------------
-- The desk

all-ten : List (Line wide)
all-ten = begun (makes-to 2 [] 10 cut ∷ makes-to 4 [] 14 cut ∷ makes-to 4 (1 ∷ 11 ∷ []) 18 exhausted ∷ [])

opaque
  unfolding more-counted more-countedᶜ from-list

  opened-only : All-pairs λ h h′ → at-desk h (with-pages 8 0) [] ≡ begun []
  opened-only = (refl , refl) , (refl , refl)

  one : All-pairs λ h h′ → at-desk h (with-pages 16 1) (pages-for (lengths 4 4)) ≡ begun (makes-to 4 [] 12 cut ∷ [])
  one = (refl , refl) , (refl , refl)

  two : All-pairs λ h h′ → at-desk h (with-pages 20 2) (pages-for (lengths 8 4)) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ [])
  two = (refl , refl) , (refl , refl)

  two-and-one : All-pairs λ h h′ → at-desk h (with-pages 21 3) (pages-for (lengths 9 4)) ≡ begun (makes-to 1 [] 9 cut ∷ makes-to 4 [] 13 cut ∷ makes-to 4 (1 ∷ 11 ∷ []) 17 cut ∷ [])
  two-and-one = (refl , refl) , (refl , refl)

  all : All-pairs λ h h′ → at-desk h (with-pages 22 3) (pages-for (lengths 10 4)) ≡ all-ten
  all = (refl , refl) , (refl , refl)

  -- With one less the last page is declined.
  one-less : All-pairs λ h h′ → at-desk h (with-pages 21 3) (pages-for (lengths 10 4)) ≡ begun (makes-to 2 [] 10 cut ∷ makes-to 4 [] 14 cut ∷ declined 14 13 ∷ [])
  one-less = (refl , refl) , (refl , refl)

  -- The same pages with the short one last. It begins at 16, so two more are needed.
  short-one-last : All-pairs λ h h′ → (at-desk h (with-pages 23 3) (pages-for (4 ∷ 4 ∷ 2 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ declined 16 15 ∷ []))
                                    × (at-desk h (with-pages 24 3) (pages-for (4 ∷ 4 ∷ 2 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ makes-to 2 (11 ∷ []) 18 exhausted ∷ []))
  short-one-last = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- A desk that keeps the old search needs 8 for all of them.
  kept : All-pairs λ h h′ → keeping h (with-pages 8 3) (pages-for (lengths 10 4)) ≡ all-ten
  kept = (refl , refl) , (refl , refl)

  -- A caller who doesn't know the end. With a credit for 7 it learns that there is more, and with one for
  -- 11 that it was over.
  not-known : All-pairs λ h h′ → (at-desk h (with-pages 19 9) (as-far 8 4 (with-pages 19 9)) ≡ begun (makes-to 3 [] 11 cut ∷ makes-to 4 (1 ∷ []) 15 cut ∷ []))
                               × (at-desk h (with-pages 23 9) (as-far 8 4 (with-pages 23 9)) ≡ begun (makes-to 3 [] 11 cut ∷ makes-to 4 (1 ∷ []) 15 cut ∷ makes-to 3 (11 ∷ []) 18 exhausted ∷ []))
  not-known = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))
