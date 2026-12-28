{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32J, closed cases with replies written by hand. The question, the codes and the tickets are CA31J's:
-- 7 of the 8 rows of `deep` win, all 8 are wanted, and three units show that they can't be had.
module CA32J.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA23F.Interval using (_to_)
open import CA29J.Ask
open import CA29J.Controls using (Shown ; shown ; show)
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Controls using (deep-code ; other-code)
open import CA32J.Pieces

open Desk book
open Batches book
open Streams book

------------------------------------------------------------------------
-- 1. The division

seven : List Nat
seven = 1 ∷ 0 ∷ 0 ∷ 1 ∷ 4 ∷ 2 ∷ 0 ∷ []

divisions : (in-pieces 2 seven ≡ (1 ∷ 0 ∷ 0 ∷ []) ∷ (1 ∷ 4 ∷ 2 ∷ []) ∷ (0 ∷ []) ∷ []) × ((in-pieces 9 seven ≡ seven ∷ []) × (in-pieces {X = Nat} 2 [] ≡ []))
divisions = refl , (refl , refl)

------------------------------------------------------------------------
-- 2. Replies piece by piece

shown-pieces : {q : Question Nat} → Pieces q → List (List Shown × Shown)
shown-pieces end            = []
shown-pieces (piece rs s p) = (map show rs , show (now s)) ∷ shown-pieces p

desk : (issued for-code : Code) → Nat → List Nat → Maybe (List (List Shown × Shown))
desk c d n ks = by (issue c 0)
  where
  all : Maybe Stream → Maybe (List (List Shown × Shown))
  all nothing             = nothing
  all (just (stream _ p)) = just (shown-pieces p)
  by : Maybe Ticket → Maybe (List (List Shown × Shown))
  by nothing  = nothing
  by (just T) = all (serve short n d ks T)

-- No unit twice, so the bounds stay. In the second piece the reply is decisive after two units of four, and the two others and all later units come back.
in-threes : desk deep-code deep-code 2 seven
          ≡ just ((shown (between (4 to 8)) 0 (4 to 8) ∷ shown (between (4 to 8)) 0 (4 to 8) ∷ shown (between (4 to 8)) 0 (4 to 8) ∷ [] , shown (between (4 to 8)) 0 (4 to 8))
                ∷ (shown (between (6 to 8)) 0 (6 to 8) ∷ shown missed 3 (7 to 7) ∷ shown missed 5 (7 to 7) ∷ [] , shown missed 5 (7 to 7))
                ∷ (shown missed 5 (7 to 7) ∷ [] , shown missed 5 (7 to 7)) ∷ [])
in-threes = refl

-- Another code is refused, also without a demand. Without a demand and with the own code there is no piece.
codes : (desk deep-code other-code 2 seven ≡ nothing) × ((desk deep-code other-code 2 [] ≡ nothing) × (desk deep-code deep-code 2 [] ≡ just []))
codes = refl , (refl , refl)

------------------------------------------------------------------------
-- 3. Stopped after the first piece, and gone on from that ticket with the other demands, also with others than were planned

ends-with : Served → List Shown × Shown
ends-with (served rs T) = map show rs , show (reply-of T)

stop-and : Nat → List Nat → Maybe ((List Shown × Shown) × Maybe (List Shown × Shown))
stop-and m ls = by (issue deep-code 0)
  where
  through : {X Y : Set} → (X → Y) → Maybe X → Maybe Y
  through f nothing  = nothing
  through f (just x) = just (f x)
  by : Maybe Ticket → Maybe ((List Shown × Shown) × Maybe (List Shown × Shown))
  by nothing  = nothing
  by (just T) = through (λ S → let U = stopped m S in ends-with U , through ends-with (batch short deep-code ls (after U))) (serve short 2 deep-code seven T)

after-one : stop-and 1 (1 ∷ 4 ∷ 2 ∷ 0 ∷ [])
          ≡ just ((shown (between (4 to 8)) 0 (4 to 8) ∷ shown (between (4 to 8)) 0 (4 to 8) ∷ shown (between (4 to 8)) 0 (4 to 8) ∷ [] , shown (between (4 to 8)) 0 (4 to 8))
                 , just (shown (between (6 to 8)) 0 (6 to 8) ∷ shown missed 3 (7 to 7) ∷ shown missed 5 (7 to 7) ∷ shown missed 5 (7 to 7) ∷ [] , shown missed 5 (7 to 7)))
after-one = refl

-- Nothing taken: no reply and the ticket as it was. More pieces than there are: all of them
none-and-all : (stop-and 0 [] ≡ just (([] , shown (between (0 to 8)) 0 (0 to 8)) , just ([] , shown (between (0 to 8)) 0 (0 to 8)))) × (stop-and 9 [] ≡ stop-and 3 [])
none-and-all = refl , refl
