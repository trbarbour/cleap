{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30J, closed cases with replies written by hand. For each part of a question there are two
-- questions that differ in it alone, stand at the same bounds, and must not share a reply.
module CA30J.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (Decisions ; exhausted ; cut)
open import CA14C.Program using (Bits)
open import CA19B.Plan using (Plan ; split)
open import CA20C.Controls using (y ; x ; z ; xyz)
open import CA23F.Interval using (Bounds ; _to_)
open import CA28F.Controls using (wins ; loses ; deep ; if-set)
open import CA28F.Inspect
open import CA29J.Ask
open import CA29J.Controls using (Shown ; shown ; show ; all-win)
open import CA30J.Exact
open import CA30J.Tied

about : Order → Nat → Nat → Decisions → Plan Nat → Question Nat
about o t f δ p = question 3 xyz o t f δ p

seven-of-deep : Question Nat
seven-of-deep = about leftmost 7 0 [] deep

------------------------------------------------------------------------
-- 1. One demand, two parts, and a decisive reply. `deep` has 7 winners of 8 rows.

one-demand : (show (demand seven-of-deep 2) ≡ shown (between (6 to 8)) 0 (6 to 8)) × (show (demand seven-of-deep 6) ≡ shown reached 3 (7 to 7))
one-demand = refl , refl

in-parts : (now (more 4 (begin seven-of-deep 2)) ≡ demand seven-of-deep 6) × (now (parts (1 ∷ 0 ∷ 1 ∷ 3 ∷ []) (begin seven-of-deep 1)) ≡ demand seven-of-deep 6) × (wins-of seven-of-deep ≡ 7)
in-parts = refl , refl , refl

-- Decided with 3 units left. Five and two more are handed back.
handed-back : show (now (parts (5 ∷ 2 ∷ []) (begin seven-of-deep 6))) ≡ shown reached 10 (7 to 7)
handed-back = refl

------------------------------------------------------------------------
-- 2. Crossing: the saved reply of one question, continued as another one. The types forbid it, so
-- this goes back to CA29J's reply, which doesn't know its question.

crossed : Question Nat → Nat → Question Nat → Nat → Shown
crossed q j r k = show (onward r k (demand q j))

bounds-of : Question Nat → Nat → Bounds
bounds-of q j = total (state (demand q j))

-- Another PLAN. All 8 rows of `all-win` win, and `deep`'s pieces say "no".
eight-of-all eight-of-deep : Question Nat
eight-of-all  = about leftmost 8 0 [] all-win
eight-of-deep = about leftmost 8 0 [] deep

other-plan : (bounds-of eight-of-deep 0 ≡ 0 to 8) × (bounds-of eight-of-all 0 ≡ 0 to 8) × (crossed eight-of-deep 0 eight-of-all 3 ≡ shown missed 0 (7 to 7)) × (show (demand eight-of-all 3) ≡ shown reached 2 (8 to 8))
           × (wins-of eight-of-all ≡ 8)
other-plan = refl , refl , refl , refl , refl

-- Other DECISIONS. The plan wants y to be true.
wants-y : Bool → Question Nat
wants-y b = about leftmost 1 0 ((y , b) ∷ []) (split x (if-set y) (if-set y))

other-decisions : (bounds-of (wants-y false) 0 ≡ 0 to 4) × (bounds-of (wants-y true) 0 ≡ 0 to 4) × (crossed (wants-y false) 0 (wants-y true) 1 ≡ shown missed 0 (0 to 0)) × (show (demand (wants-y true) 1) ≡ shown reached 0 (4 to 4))
other-decisions = refl , refl , refl , refl

-- Other FUEL. The whole replies are equal, and the searches still end differently.
with-fuel : Nat → Question Nat
with-fuel f = about leftmost 7 f [] deep

other-fuel : (demand (with-fuel 0) 3 ≡ demand (with-fuel 3) 0) × (says-of (with-fuel 0) ≡ cut) × (says-of (with-fuel 3) ≡ exhausted)
other-fuel = refl , refl , refl

-- Another TARGET. The verdict is right, but the units don't add up: one unit is enough for 4 rows.
four-of-deep : Question Nat
four-of-deep = about leftmost 4 0 [] deep

other-target : (crossed seven-of-deep 2 four-of-deep 0 ≡ shown reached 0 (6 to 8)) × (show (demand four-of-deep 2) ≡ shown reached 1 (4 to 8))
other-target = refl , refl

-- Another ORDER. Both orders stand at 2 to 8 after three units, with different splits closed. A fourth one, the leftmost,
-- gives 4 to 8 from the one state and 3 to 7 from the other.
lopsided : Plan Nat
lopsided = split x (split y (split z wins wins) (split z wins loses)) (split y wins (split z wins wins))

in-order : Order → Question Nat
in-order o = about o 8 0 [] lopsided

other-order : (bounds-of (in-order widest) 3 ≡ 2 to 8) × (bounds-of (in-order leftmost) 3 ≡ 2 to 8) × (crossed (in-order widest) 3 (in-order leftmost) 1 ≡ shown (between (4 to 8)) 0 (4 to 8))
            × (show (demand (in-order leftmost) 4) ≡ shown missed 0 (3 to 7))
other-order = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. The desk. Two questions with codes of two numbers, and no other.

book : Code → Maybe (Question Nat)
book (8 ∷ 0 ∷ []) = just eight-of-deep
book (8 ∷ 1 ∷ []) = just eight-of-all
book _            = nothing

open Desk book
open Safe book

shown-by : Maybe Ticket → Maybe Shown
shown-by nothing  = nothing
shown-by (just T) = just (show (reply-of T))

at-desk : (shown-by (then-more (8 ∷ 0 ∷ []) 3 (issue (8 ∷ 0 ∷ []) 0)) ≡ just (shown missed 0 (7 to 7))) × (shown-by (issue (8 ∷ 0 ∷ []) 3) ≡ just (shown missed 0 (7 to 7)))
        × (shown-by (then-more (8 ∷ 1 ∷ []) 3 (issue (8 ∷ 0 ∷ []) 0)) ≡ nothing) × (shown-by (issue (8 ∷ 2 ∷ []) 3) ≡ nothing) × (shown-by (issue (8 ∷ []) 3) ≡ nothing)
at-desk = refl , refl , refl , refl , refl

codes : (same-code (8 ∷ 0 ∷ []) (8 ∷ 0 ∷ []) ≡ true) × (same-code (8 ∷ []) (8 ∷ 0 ∷ []) ≡ false) × (same-code (8 ∷ 0 ∷ []) (8 ∷ []) ≡ false) × (same-code (18446744073709551616 ∷ []) (18446744073709551617 ∷ []) ≡ false)
codes = refl , refl , refl , refl
