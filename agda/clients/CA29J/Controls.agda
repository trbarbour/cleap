{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29J, closed cases with replies written by hand, and wrong ways to decide refuted. The plans
-- are CA28F's, over three requested keys, so eight rows at most.
module CA29J.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted ; cut ; search ; outcome)
open import CA19B.Plan using (Plan ; split ; tree)
open import CA20C.Controls using (x ; xyz)
open import CA23F.Interval using (Bounds ; _to_)
open import CA23F.Truth using (final)
open import CA28F.Controls using (wins ; deep ; hopeless ; uneven ; huge)
open import CA28F.Inspect
open import CA29J.Ask
open import Agda.Builtin.Nat using (_<_)

-- What can be read off a reply: the verdict, the units left and the bounds
record Shown : Set where
  constructor shown
  field
    said   : Verdict
    left   : Nat
    bounds : Bounds

show : {A : Set} → Reply A → Shown
show r = shown (says r) (credit r) (total (state r))

at-least : Nat → Nat → Plan Nat → Shown
at-least t k p = show (asked 3 xyz leftmost t k 0 [] p)

------------------------------------------------------------------------
-- 1. `deep` has 7 winners of 8 rows. The bounds are 0 to 8, 4 to 8, 6 to 8 and 7 to 7 after 0, 1, 2 and 3 units.

seven : final 3 xyz [] deep ≡ 7
seven = refl

-- Each question stops at the first bounds that decide it, and the other units are handed back.
stops-early : (at-least 1 9 deep ≡ shown reached 8 (4 to 8)) × (at-least 4 9 deep ≡ shown reached 8 (4 to 8)) × (at-least 5 9 deep ≡ shown reached 7 (6 to 8))
            × (at-least 7 9 deep ≡ shown reached 6 (7 to 7)) × (at-least 8 9 deep ≡ shown missed 6 (7 to 7))
stops-early = refl , refl , refl , refl , refl

-- No row wanted, and more rows than there are: no unit is used.
trivial : (at-least 0 9 deep ≡ shown reached 9 (0 to 8)) × (at-least 0 0 deep ≡ shown reached 0 (0 to 8)) × (at-least 9 9 deep ≡ shown missed 9 (0 to 8))
trivial = refl , refl , refl

-- THE TARGET IS THE UPPER BOUND. All 8 rows may still win, so nothing is decided until the upper bound falls.
at-the-top : (at-least 8 0 deep ≡ shown (between (0 to 8)) 0 (0 to 8)) × (at-least 8 1 deep ≡ shown (between (4 to 8)) 0 (4 to 8)) × (at-least 8 2 deep ≡ shown (between (6 to 8)) 0 (6 to 8))
at-the-top = refl , refl , refl

------------------------------------------------------------------------
-- 2. Units in two parts

first-two : Reply Nat
first-two = asked 3 xyz leftmost 7 2 0 [] deep

resumes : (show first-two ≡ shown (between (6 to 8)) 0 (6 to 8)) × (go-on 3 xyz leftmost 7 4 first-two ≡ asked 3 xyz leftmost 7 6 0 [] deep) × (show (go-on 3 xyz leftmost 7 4 first-two) ≡ shown reached 3 (7 to 7))
resumes = refl , refl , refl

-- Another question from the same pieces: no unit is needed for 6 rows.
other-target : show (go-on 3 xyz leftmost 6 0 first-two) ≡ shown reached 0 (6 to 8)
other-target = refl

------------------------------------------------------------------------
-- 3. The verdict isn't the search's. Without fuel it is cut, and it stays so.

still-cut : (at-least 1 5 hopeless ≡ shown missed 4 (0 to 0)) × (search-says 0 [] hopeless ≡ cut) × (search 0 [] (tree hopeless) ≡ outcome [] cut)
          × (at-least 1 5 deep ≡ shown reached 4 (4 to 8)) × (search-says 0 [] deep ≡ cut) × (search-says 3 [] deep ≡ exhausted)
still-cut = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. The order may decide how many units a question needs, and not the verdict. `uneven` has one winner.

orders : (show (asked 3 xyz leftmost 3 9 0 [] uneven) ≡ shown missed 5 (1 to 1)) × (show (asked 3 xyz widest 3 9 0 [] uneven) ≡ shown missed 6 (0 to 2))
orders = refl , refl

------------------------------------------------------------------------
-- 5. Large numbers

large : (verdict (huge + 1) (huge to (huge + huge)) ≡ between (huge to (huge + huge))) × (verdict huge (huge to (huge + huge)) ≡ reached) × (verdict (huge + huge + 1) (huge to (huge + huge)) ≡ missed)
large = refl , refl , refl

------------------------------------------------------------------------
-- 6. Wrong ways

-- "Missed" already if the target is the upper bound
hasty : Nat → Bounds → Verdict
hasty t (a to b) = judge (a < t) (b < suc t) (a to b)

all-win : Plan Nat
all-win = split x wins wins

too-hasty : (hasty 8 (total (pieces 3 xyz 0 [] all-win)) ≡ missed) × (final 3 xyz [] all-win ≡ 8) × (verdict 8 (total (pieces 3 xyz 0 [] all-win)) ≡ between (0 to 8))
too-hasty = refl , refl , refl

-- A second part that begins with the whole plan again, and with the units that are left
from-the-start : Shown
from-the-start = show (asked 3 xyz leftmost 7 (credit first-two + 1) 0 [] deep)

forgets : (from-the-start ≡ shown (between (4 to 8)) 0 (4 to 8)) × (show (go-on 3 xyz leftmost 7 1 first-two) ≡ shown reached 0 (7 to 7))
forgets = refl , refl
