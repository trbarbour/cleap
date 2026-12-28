{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30S, small cases with everything that is said, and all sums, written by hand. The search and the
-- lines are those of CA29K.Controls, and the sums stand as in CA30L.Controls: one pair after each
-- command, then one after the first word at the end, and one after each last frame.
module CA30S.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11J.RoundsStores using (list; compressed) renaming (Keeping to Store)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; answered; there)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Command; tell; text-of)
open import CA26Q.Desk using (told)
open import CA27I.Controls using (wide; one; all-within)
open import CA27Q.Shared as S using ()
open import CA29K.Controls using (frame; last-size; Result; counted; opens; ok; free; remade; makes; in-place; no-more; last)
open import CA29K.Frames using (notice; full)
open import CA29K.Room using (Line; passed; withheld; out-of-room; says)
open import CA30L.Kept using (Sums; owing; Desk; _with-room_owing_and_)
open import CA30M.Returning using (When-short; keep-it; refuse-it)
open import CA30S.Joined
open import CA30S.Compared

desk : (credit allowance room slots : Nat) → Desk wide
desk C P R S = S.opening-desk wide C P 1000 S with-room R owing 3 and 0

run : When-short → (commands credit allowance room slots : Nat) → List (Command wide) → Result
run σ m C P R S cs = counted (Joined.serve wide σ frame notice full m (says wide cs) (desk C P R S))

sums : When-short → (commands credit allowance room slots : Nat) → List (Command wide) → List Sums
sums σ m C P R S cs = Joined.books wide σ frame notice full m (says wide cs) (desk C P R S)

module W = Wrong wide keep-it frame notice full

-- The last command is a page that isn't sent.
Two : Store → Store → List (Command wide)
Two h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 0 (work 9) ∷ tell 1 (work 9) ∷ tell 0 (all-within 99) ∷ text-of 0 ∷ []

-- Both searches in turn: a page of the second, a long one of the first, its replay, and a short one.
Turns : Store → Store → List (Command wide)
Turns h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 0 (work 9) ∷ tell 1 (work 9) ∷ tell 1 one ∷ tell 0 (all-within 99) ∷ tell 0 (work 9) ∷ tell 0 (all-within 4) ∷ text-of 0 ∷ []

declined : (number free : Nat) → Line wide
declined T C = free (passed (S.passed (told (G.declined T C))))

-- What both owe, with 3 for the word before the last frames.
both : (T U : Nat) → Nat
both T U = 3 + (last-size 0 T + last-size 1 U)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The commands end with a page that is one symbol too long. Its replay is set aside from then on, and
  -- is made for the last frame.
  at-the-cap : All-pairs λ h h′ → (run keep-it 5 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
      ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 0 6 ∷ last 0 8 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6)))
    × (sums keep-it 5 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
      ≡ owing (3 + last-size 0 8) 8 ∷ owing (both 8 6) 14 ∷ owing (both 8 6) 6 ∷ owing (both 8 6) 0 ∷ owing (both 8 6) 8 ∷ owing (last-size 0 8 + last-size 1 6) 8 ∷ owing (last-size 0 8) 8 ∷ owing 0 0 ∷ [])
  at-the-cap = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- With one credit less the old search is kept and nothing is set aside, or the page is declined.
  one-too-few : All-pairs λ h h′ → sums keep-it 5 21 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
    ≡ owing (3 + last-size 0 8) 8 ∷ owing (both 8 6) 14 ∷ owing (both 8 6) 6 ∷ owing (both 8 6) 0 ∷ owing (both 8 6) 0 ∷ owing (last-size 0 8 + last-size 1 6) 0 ∷ owing (last-size 0 8) 0 ∷ owing 0 0 ∷ []
  one-too-few = (refl , refl) , (refl , refl)
  one-too-few-declined : All-pairs λ h h′ → run refuse-it 5 21 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ declined 8 7 ∷ no-more ∷ last 1 0 6 ∷ last 0 0 8 ∷ []) , 27 + (last-size 0 8 + last-size 1 6))
  one-too-few-declined = (refl , refl) , (refl , refl)

  -- In turn. The long page is one symbol too long. After its replay a shorter one is sent, and then the
  -- commands end, with the room used to the last symbol.
  turns : All-pairs λ h h′ → (run keep-it 8 30 99 (45 + (last-size 0 12 + last-size 1 8)) 2 (Turns h h′)
      ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ makes 10 withheld ∷ remade 8 (ok there) ∷ makes 4 (ok (answered [] 12 cut))
            ∷ no-more ∷ last 1 0 8 ∷ last 0 0 12 ∷ []) , 45 + (last-size 0 12 + last-size 1 8)))
    × (sums keep-it 8 30 99 (45 + (last-size 0 12 + last-size 1 8)) 2 (Turns h h′)
      ≡ owing (3 + last-size 0 8) 8 ∷ owing (both 8 6) 14 ∷ owing (both 8 6) 6 ∷ owing (both 8 6) 0 ∷ owing (both 8 8) 0 ∷ owing (both 8 8) 8 ∷ owing (both 8 8) 0 ∷ owing (both 12 8) 0
        ∷ owing (last-size 0 12 + last-size 1 8) 0 ∷ owing (last-size 0 12) 0 ∷ owing 0 0 ∷ [])
  turns = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- With one symbol more the long page is sent. Then no notice fits, and the last frames come at once.
  turns-longer : All-pairs λ h h′ → run keep-it 8 30 99 (46 + (last-size 0 12 + last-size 1 8)) 2 (Turns h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ makes 10 (ok (answered (1 ∷ 11 ∷ []) 18 exhausted))
          ∷ free out-of-room ∷ last 1 0 8 ∷ last 0 0 18 ∷ []) , 46 + (last-size 0 18 + last-size 1 8))
  turns-longer = (refl , refl) , (refl , refl)

  -- The room ends right after the notice. The first word is the only one before the last frames.
  room-ends : All-pairs λ h h′ → run keep-it 9 22 99 (24 + (last-size 0 8 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ free out-of-room ∷ last 1 0 6 ∷ last 0 8 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6))
  room-ends = (refl , refl) , (refl , refl)

  -- The wrong desks. One forgets that 8 are set aside after the notice.
  forgotten : W.books-by W.stale 5 (says wide (Two list list)) (desk 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2)
    ≡ owing (3 + last-size 0 8) 8 ∷ owing (both 8 6) 14 ∷ owing (both 8 6) 6 ∷ owing (both 8 6) 0 ∷ owing (both 8 6) 0 ∷ owing (last-size 0 8 + last-size 1 6) 0 ∷ owing (last-size 0 8) 0 ∷ owing 0 0 ∷ []
  forgotten = refl

  -- The other keeps the room for a number that wasn't reached. It stops while a notice would still fit. The
  -- right one sends that notice, and its caller is done.
  too-much : counted (W.serve-by W.ahead 9 (says wide (Two list list)) (desk 22 99 (25 + (last-size 0 8 + last-size 1 6)) 2))
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ free out-of-room ∷ last 1 0 6 ∷ last 0 8 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6))
  too-much = refl
  not-too-much : run keep-it 9 22 99 (25 + (last-size 0 8 + last-size 1 6)) 2 (Two list list)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ free withheld ∷ []) , 22)
  not-too-much = refl
