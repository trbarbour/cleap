{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31M, small cases with everything that is said, and all sums, written by hand. The search and the
-- lines are those of CA29K.Controls: 18 transitions, with answers after 6, 8, 15 and 17 of them. The sums
-- stand as in CA30L.Controls: one pair after each command, then one after the first word at the end, and
-- one after each last frame.
module CA31M.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11J.RoundsStores using (list; compressed) renaming (Keeping to Store)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; answered; there; suspended)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Command; tell; text-of; close)
open import CA26Q.Desk using (told; closed)
open import CA27I.Controls using (wide; one; all-within)
open import CA27Q.Shared as S using ()
open import CA29K.Controls using (frame; last-size; Result; counted; opens; ok; free; remade; makes; in-place; no-more; last)
open import CA29K.Frames using (notice; full)
open import CA29K.Room using (Line; passed; withheld; out-of-room; says)
open import CA30L.Kept using (Sums; owing; Desk; _with-room_owing_and_)
open import CA30M.Returning using (When-short; keep-it; refuse-it)
open import CA31M.Adding
open import CA31M.Compared

desk : (credit room : Nat) → Desk wide
desk C R = S.opening-desk wide C 99 1000 3 with-room R owing 3 and 0

run : When-short → (commands credit room : Nat) → List (Command wide) → Result
run σ m C R cs = counted (Adding.serve wide σ frame notice full m (says wide cs) (desk C R))

sums : When-short → (commands credit room : Nat) → List (Command wide) → List Sums
sums σ m C R cs = Adding.books wide σ frame notice full m (says wide cs) (desk C R)

module W = Wrong wide keep-it frame notice full

-- Three stored searches, at 8, 6 and 0. Two are replayed, small pages of two others come between, and
-- then there is a long page of the first.
Mixed : Store → Store → List (Command wide)
Mixed h h′ = opens h 8 ∷ opens h′ 6 ∷ opens h 0 ∷ tell 0 (work 9) ∷ tell 1 (work 9) ∷ tell 2 one ∷ tell 1 one ∷ tell 0 (all-within 99) ∷ []

-- The first search goes on in small pages, so its number grows. In between the second is asked, and closed.
Grows : Store → Store → List (Command wide)
Grows h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 0 (work 9) ∷ tell 1 (work 9) ∷ tell 0 one ∷ tell 1 one ∷ tell 0 one ∷ close 1 ∷ tell 0 one ∷ text-of 0 ∷ []

declined : (number free : Nat) → Line wide
declined T C = free (passed (S.passed (told (G.declined T C))))

-- The last frames of three searches, and of the first two.
three : (T U V : Nat) → Nat
three T U V = last-size 0 T + (last-size 1 U + last-size 2 V)
two : (T U : Nat) → Nat
two T U = last-size 0 T + last-size 1 U

-- One symbol too few for the long page, and just enough.
short enough : Nat
short  = 62 + three 18 8 6
enough = 63 + three 18 8 6

-- All before the long page.
opening : Store → Store → List (Line wide)
opening h h′ = in-place 0 8 ∷ in-place 1 6 ∷ in-place 2 0 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 6 (ok (answered (2 ∷ []) 6 cut)) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ []
opening-sums : List Sums
opening-sums = owing (3 + last-size 0 8) 8 ∷ owing (3 + two 8 6) 14 ∷ owing (3 + three 8 6 0) 14 ∷ owing (3 + three 8 6 0) 6 ∷ owing (3 + three 8 6 0) 0 ∷ owing (3 + three 8 6 6) 0 ∷ owing (3 + three 8 8 6) 0 ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- With 8 free, which is the number. The page isn't sent, and right after the notice the commands end. 8 are
  -- set aside from then on, and no more, and they are replayed for the last frame.
  at-the-number : All-pairs λ h h′ → (run keep-it 8 22 short (Mixed h h′ ++ text-of 0 ∷ [])
      ≡ (opening h h′ ++ makes 10 withheld ∷ no-more ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 8 8 ∷ [] , 51 + three 8 8 6))
    × (sums keep-it 8 22 short (Mixed h h′ ++ text-of 0 ∷ [])
      ≡ opening-sums ++ owing (3 + three 8 8 6) 8 ∷ owing (three 8 8 6) 8 ∷ owing (two 8 8) 8 ∷ owing (last-size 0 8) 8 ∷ owing 0 0 ∷ [])
  at-the-number = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- The same if pages can be declined: with 8 this one isn't.
  not-declined : All-pairs λ h h′ → run refuse-it 8 22 short (Mixed h h′ ++ text-of 0 ∷ []) ≡ run keep-it 8 22 short (Mixed h h′ ++ text-of 0 ∷ [])
  not-declined = (refl , refl) , (refl , refl)

  -- With one credit less nothing is set aside. The old search is kept, or the page is declined.
  one-too-few : All-pairs λ h h′ → (run keep-it 8 21 short (Mixed h h′ ++ text-of 0 ∷ [])
      ≡ (opening h h′ ++ makes 10 withheld ∷ no-more ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 0 8 ∷ [] , 51 + three 8 8 6))
    × (sums keep-it 8 21 short (Mixed h h′ ++ text-of 0 ∷ [])
      ≡ opening-sums ++ owing (3 + three 8 8 6) 0 ∷ owing (three 8 8 6) 0 ∷ owing (two 8 8) 0 ∷ owing (last-size 0 8) 0 ∷ owing 0 0 ∷ [])
  one-too-few = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))
  one-too-few-declined : All-pairs λ h h′ → run refuse-it 8 21 short (Mixed h h′ ++ text-of 0 ∷ [])
    ≡ (opening h h′ ++ declined 8 7 ∷ no-more ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 0 8 ∷ [] , 55 + three 8 8 6)
  one-too-few-declined = (refl , refl) , (refl , refl)

  -- With one symbol more the page is sent, and the 8 are free again.
  sent : All-pairs λ h h′ → (run keep-it 8 22 enough (Mixed h h′ ++ text-of 0 ∷ [])
      ≡ (opening h h′ ++ makes 10 (ok (answered (1 ∷ 11 ∷ []) 18 exhausted)) ∷ no-more ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 0 18 ∷ [] , enough))
    × (sums keep-it 8 22 enough (Mixed h h′ ++ text-of 0 ∷ [])
      ≡ opening-sums ++ owing (3 + three 18 8 6) 0 ∷ owing (three 18 8 6) 0 ∷ owing (two 18 8) 0 ∷ owing (last-size 0 18) 0 ∷ owing 0 0 ∷ [])
  sent = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- Asked again right after the notice, the search has to be replayed first, and nothing more is set aside.
  -- After the replay the same page is tried again, and again 8 are set aside: 30 pay for all.
  Again : Store → Store → List (Command wide)
  Again h h′ = Mixed h h′ ++ tell 0 (all-within 99) ∷ tell 0 (work 9) ∷ tell 0 (all-within 99) ∷ text-of 0 ∷ []

  again : All-pairs λ h h′ → (run refuse-it 11 30 short (Again h h′)
      ≡ (opening h h′ ++ makes 10 withheld ∷ free (ok (suspended 8)) ∷ remade 8 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 8 8 ∷ [] , 59 + three 8 8 6))
    × (sums refuse-it 11 30 short (Again h h′)
      ≡ opening-sums ++ owing (3 + three 8 8 6) 8 ∷ owing (3 + three 8 8 6) 8 ∷ owing (3 + three 8 8 6) 0 ∷ owing (3 + three 8 8 6) 8 ∷ owing (three 8 8 6) 8 ∷ owing (two 8 8) 8 ∷ owing (last-size 0 8) 8 ∷ owing 0 0 ∷ [])
  again = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- A number that grows. 8 are free all the time. They pay for a page from 8, and not for the next, from 15.
  -- That the other search is closed doesn't help.
  outgrown : All-pairs λ h h′ → run refuse-it 9 22 999 (Grows h h′)
    ≡ (in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 7 (ok (answered (1 ∷ []) 15 cut)) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut))
         ∷ declined 15 8 ∷ free (passed (S.passed closed)) ∷ declined 15 8 ∷ no-more ∷ last 0 0 15 ∷ [] , 60 + last-size 0 15)
  outgrown = (refl , refl) , (refl , refl)

  -- With 15 free it goes on, and with 14 it doesn't.
  still-covered : All-pairs λ h h′ → fst (run refuse-it 7 29 999 (Grows h h′)) ≡ fst (run keep-it 7 29 999 (Grows h h′))
  still-covered = (refl , refl) , (refl , refl)
  just-outgrown : All-pairs λ h h′ → fst (run refuse-it 7 28 999 (Grows h h′))
    ≡ in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 7 (ok (answered (1 ∷ []) 15 cut)) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ declined 15 14 ∷ no-more ∷ last 1 0 8 ∷ last 0 0 15 ∷ []
  just-outgrown = (refl , refl) , (refl , refl)

  -- The wrong desks. One sets the 8 aside twice.
  twice : W.books-by W.twice 8 (says wide (Mixed list list ++ text-of 0 ∷ [])) (desk 22 short)
    ≡ opening-sums ++ owing (3 + three 8 8 6) 16 ∷ owing (three 8 8 6) 16 ∷ owing (two 8 8) 16 ∷ owing (last-size 0 8) 16 ∷ owing 0 8 ∷ []
  twice = refl

  -- The other forgets the last frame of the search. In a room that holds the last frames and a notice too
  -- few it goes on, and sends more than there is room for. The right one stops.
  too-long : counted (W.serve-by W.onto-rest 9 (says wide (Mixed list list ++ tell 0 (work 9) ∷ text-of 0 ∷ [])) (desk 22 (52 + three 8 8 6)))
    ≡ (opening list list ++ makes 10 withheld ∷ remade 8 (ok there) ∷ no-more ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 0 8 ∷ [] , 53 + three 8 8 6)
  too-long = refl
  not-too-long : run keep-it 9 22 (52 + three 8 8 6) (Mixed list list ++ tell 0 (work 9) ∷ text-of 0 ∷ [])
    ≡ (opening list list ++ makes 10 withheld ∷ free out-of-room ∷ last 2 0 6 ∷ last 1 0 8 ∷ last 0 8 8 ∷ [] , 51 + three 8 8 6)
  not-too-long = refl
