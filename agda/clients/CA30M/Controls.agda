{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30M, small cases with everything that is said written by hand. The search is CA27I's
-- `wide`: 18 transitions, with the answers 2, 12, 1 and 11 after 6, 8, 15 and 17 of them. Lines, rooms
-- and sizes are written as in CA29K.Controls.
module CA30M.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11F.Machine using (length)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; move-to; answered; there; suspended)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Command; tell; text-of)
open import CA26Q.Desk using (told)
open import CA27I.Controls using (wide; one; all-within)
open import CA27Q.Shared as S using ()
open import CA29K.Compared as K using ()
open import CA29K.Controls using (frame; last-size; Result; counted; opens; ok; free; remade; makes; in-place; no-more; last) renaming (run to run-before)
open import CA29K.Frames using (notice; full)
open import CA29K.Room
open import CA30M.Returning
open import CA30M.Compared

private
  module Keeps = Returning wide keep-it frame notice full
  module Declines = Returning wide refuse-it frame notice full
  module By = K.Wrong wide frame notice full

run : When-short → (commands credit allowance room slots : Nat) → List (Command wide) → Result
run keep-it   m C P R S cs = counted (Keeps.all-lines m (says wide cs) (Keeps.start C P R 1000 S))
run refuse-it m C P R S cs = counted (Declines.all-lines m (says wide cs) (Declines.start C P R 1000 S))

-- The same for a desk by its way to serve one command.
run-by : (Command wide → Desk wide → Sending.Served wide frame notice full) → (commands credit allowance room slots : Nat) → List (Command wide) → Result
run-by f m C P R S cs = counted (By.serve-by f m (says wide cs) (S.opening-desk wide C P 1000 S with-room R))

declined : (number free : Nat) → Line wide
declined T C = free (passed (S.passed (told (G.declined T C))))

-- Two searches come to 8 and to 6. The last command is a page of the first, 14 symbols long.
Two : Keeping → Keeping → List (Command wide)
Two h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 0 (work 9) ∷ tell 1 (work 9) ∷ tell 0 (all-within 99) ∷ text-of 0 ∷ []

-- The second hasn't been replayed yet, so 6 are set aside for it.
Waits : Keeping → Keeping → List (Command wide)
Waits h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 0 (work 9) ∷ tell 0 (all-within 99) ∷ text-of 0 ∷ []

-- A page from 6 that is too long, a replay, and a page of one answer.
Again : Keeping → List (Command wide)
Again h = opens h 6 ∷ tell 0 (work 9) ∷ tell 0 (all-within 99) ∷ tell 0 (work 9) ∷ tell 0 one ∷ text-of 0 ∷ []

-- After the page the second search moves.
Moves-on : Keeping → Keeping → List (Command wide)
Moves-on h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 0 (work 9) ∷ tell 1 (work 9) ∷ tell 0 (all-within 99) ∷ tell 1 (move-to h) ∷ text-of 0 ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The page is one symbol too long, and no command is left. With 8 free, the first search is
  -- replayed at the end, from what was set aside before the page was made.
  at-the-cap : All-pairs λ h h′ → run keep-it 5 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 0 6 ∷ last 0 8 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6))
  at-the-cap = (refl , refl) , (refl , refl)

  -- With one less the old search is kept, and nothing has to be replayed.
  one-too-few : All-pairs λ h h′ → run keep-it 5 21 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 0 6 ∷ last 0 0 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6))
  one-too-few = (refl , refl) , (refl , refl)

  -- Or the page is declined, and nothing of it is made.
  one-too-few-declined : All-pairs λ h h′ → run refuse-it 5 21 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ declined 8 7 ∷ no-more ∷ last 1 0 6 ∷ last 0 0 8 ∷ []) , 27 + (last-size 0 8 + last-size 1 6))
  one-too-few-declined = (refl , refl) , (refl , refl)

  -- 7 are free and 6 set aside for the second search. Together they would do for the 8 of the first,
  -- but they aren't used, and the second has its own at the end. With 8 free both are replayed there.
  not-from-others : All-pairs λ h h′ → run keep-it 4 21 99 (32 + (last-size 0 18 + last-size 1 6)) 2 (Waits h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 6 6 ∷ last 0 0 8 ∷ []) , 21 + (last-size 0 8 + last-size 1 6))
  not-from-others = (refl , refl) , (refl , refl)
  both-at-the-end : All-pairs λ h h′ → run keep-it 4 22 99 (32 + (last-size 0 18 + last-size 1 6)) 2 (Waits h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 6 6 ∷ last 0 8 8 ∷ []) , 21 + (last-size 0 8 + last-size 1 6))
  both-at-the-end = (refl , refl) , (refl , refl)

  -- With one symbol more the page is sent, and all is as at CA29K's desk. Nothing is replayed.
  fits : All-pairs λ h h′ → run keep-it 5 22 99 (35 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′) ≡ run-before 5 22 99 (35 + (last-size 0 18 + last-size 1 6)) 2 (Two h h′)
  fits = (refl , refl) , (refl , refl)
  fits-as : run keep-it 5 22 99 (35 + (last-size 0 18 + last-size 1 6)) 2 (Two list list)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 (ok (answered (1 ∷ 11 ∷ []) 18 exhausted)) ∷ no-more ∷ last 1 0 6 ∷ last 0 0 18 ∷ []) , 35 + (last-size 0 18 + last-size 1 6))
  fits-as = refl

  -- After a replay the pages go on from 6. The answer 12 is the first of the page that didn't fit.
  goes-on : All-pairs λ h _ → run keep-it 5 12 99 (28 + last-size 0 18) 1 (Again h)
    ≡ ((in-place 0 6 ∷ remade 6 (ok there) ∷ makes 12 withheld ∷ remade 6 (ok there) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ no-more ∷ last 0 0 8 ∷ []) , 27 + last-size 0 8)
  goes-on = (refl , refl) , (refl , refl)

  -- The room ends after the notice, and not the commands. The search is replayed then too.
  room-ends : All-pairs λ h _ → run keep-it 5 12 99 (14 + last-size 0 6) 1 (Again h)
    ≡ ((in-place 0 6 ∷ remade 6 (ok there) ∷ makes 12 withheld ∷ free out-of-room ∷ last 0 6 6 ∷ []) , 14 + last-size 0 6)
  room-ends = (refl , refl) , (refl , refl)

  -- The 8 that were free are set aside now, so a move of the second search isn't covered. The wrong desk
  -- lets it have them, and replays 28 in all with a credit of 22.
  nothing-lent : All-pairs λ h h′ → run keep-it 6 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Moves-on h h′)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ declined 6 0 ∷ no-more ∷ last 1 0 6 ∷ last 0 8 8 ∷ []) , 29 + (last-size 0 8 + last-size 1 6))
  nothing-lent = (refl , refl) , (refl , refl)
  lent : run-by (Wrong.lending wide keep-it frame notice full) 6 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Moves-on list list)
    ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ free (ok (suspended 6)) ∷ no-more ∷ last 1 6 6 ∷ last 0 8 8 ∷ []) , 27 + (last-size 0 8 + last-size 1 6))
  lent = refl
