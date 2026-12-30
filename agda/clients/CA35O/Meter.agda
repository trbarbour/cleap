{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35O, what computes: CA29O's check of a page with a limit on its work.
--
-- A unit of work is one look: at the next place of the list of rows, whether a row or the end is there, and
-- then at that row; or at the row that would come behind the page, the look-ahead. Each look is paid for
-- first. So without a unit nothing of the list is asked for, and whoever makes it needs not make it.
--
-- The rows are read once, not twice as in `verdict`. The reason of a refusal is the same (Cost): that a page
-- is too long comes before that a row is wrong, and so after a wrong row only the length matters. Such a
-- place costs as much, and its row isn't looked at. The question, the next number and the status have no
-- rows. They are free.
module CA35O.Meter where

open import Kics.Base
open import Kics.Runtime using (Status)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (ended)
open import CA13D.General using (size)
open import CA28K.Check using (checks ; none-at ; opposite ; same-status) renaming (check to is-row)
open import CA29O.Page
open import CA31O.Sequence using (Row)
open import Agda.Builtin.Nat using (_==_)

-- What the rows of a page say, and the work that is left
data Looked : Set where
  out     : Looked                                  -- more would have to be paid
  long    : (left : Nat) → Looked
  wrong   : (left : Nat) → Looked                   -- a row is wrong, and the page isn't too long
  right   : (next room left : Nat) → Looked         -- `room` rows more could have come

-- After a wrong row
only-length : (work most : Nat) → List Row → Looked
only-length zero    _       _        = out
only-length (suc w) _       []       = wrong w
only-length (suc w) zero    (_ ∷ _)  = long w
only-length (suc w) (suc m) (_ ∷ vs) = only-length w m vs

data Checked : Set where
  finished : Maybe Refusal → (left : Nat) → Checked
  ran-out  : Checked                                 -- all work is used, and nothing is known of the page

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc _) = false

module _ (p t b c fuel : Nat) where

  look    : (work most i : Nat) → List Row → Looked
  look-on : Bool → (work most i : Nat) → List Row → Looked
  look zero    _       i _        = out
  look (suc w) m       i []       = right i m w
  look (suc w) zero    i (_ ∷ _)  = long w
  look (suc w) (suc m) i (v ∷ vs) = look-on (is-row p t b c fuel i v) w m (suc i) vs
  look-on true  w m i vs = look w m i vs
  look-on false w m i vs = only-length w m vs

  -- The rows are right, and i is the number behind them.
  following : (room : Nat) (more none : Bool) → Maybe Refusal
  following room more none = first-of (is-zero room || none) too-short (first-of (same-bool more (opposite none)) wrong-more nothing)

  look-ahead : (work i room : Nat) (more : Bool) → Checked
  look-ahead zero    i room more = ran-out
  look-ahead (suc w) i room more = finished (following room more (none-at p t b c fuel i)) w

  flags : (next-right status-right : Bool) → (work i room : Nat) (more : Bool) → Checked
  flags false _     w i room more = finished (just wrong-next) w
  flags true  false w i room more = finished (just wrong-status) w
  flags true  true  w i room more = look-ahead w i room more

  judged : Looked → (next : Nat) (more : Bool) (end : Status) → Checked
  judged out              next more end = ran-out
  judged (long w)         next more end = finished (just too-long) w
  judged (wrong w)        next more end = finished (just wrong-row) w
  judged (right i room w) next more end = flags (next == i) (same-status end (ended ((b + c) ≤ᵇ fuel))) w i room more

metered    : (work : Nat) → Question → Page → Checked
metered-if : Bool → (work : Nat) → Question → Page → Checked
metered w q h@(page about _ _ _ _) = metered-if (same-question about q) w q h
metered-if false w _                              _                            = finished (just other-question) w
metered-if true  w (asks p t b c fuel start most) (page _ rows next more end) = judged p t b c fuel (look p t b c fuel w most start rows) next more end

------------------------------------------------------------------------
-- What a check costs: the places, and the look-ahead if nothing was wrong before it

-- The places of the list that are looked at. The last one is the end, or the first row too many.
places : (most : Nat) → List Row → Nat
places _       []       = 1
places zero    (_ ∷ _)  = 1
places (suc m) (_ ∷ vs) = suc (places m vs)

one-if : Bool → Nat
one-if true  = 1
one-if false = 0

cost    : Question → Page → Nat
cost-if : Bool → Question → Page → Nat
cost q h@(page about _ _ _ _) = cost-if (same-question about q) q h
cost-if false _                              _                         = 0
cost-if true  (asks p t b c fuel start most) (page _ rows next _ end) =
  places most rows + one-if (fits most rows && (checks p t b c fuel start rows && ((next == (start + size rows)) && same-status end (ended ((b + c) ≤ᵇ fuel)))))
