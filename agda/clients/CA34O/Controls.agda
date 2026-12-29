{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34O, small cases, with CA31O.Controls' equation: x + 2 y = 4, x up to 4 and y up to 2. Three answers
-- from fuel 5 on, and the search ends at 6. All that is expected is written by hand.
module CA34O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA29O.Page
open import CA29O.Controls using (of-search)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive as Adaptive using (Answerer ; passed ; refused ; Standing ; none-yet ; none-ever ; rows-left ; standing ; doubling ; halving ; insisting)
open import CA33O.Controls using (always-honest ; one-at-most ; once)
open import CA34O.Budgeted

from : Policy → Answerer → (fuel start : Nat) → Budget → Begun
from policy answer fuel start b = from-zero policy answer 0 4 4 2 fuel start b

------------------------------------------------------------------------
-- Each budget alone ends it

no-commands : from (blind (insisting 0)) always-honest 5 0 (budget 0 9 9) ≡ begun (no-command (at 5 0 0 0 true cut) (budget 0 9 9) 1 (passed (of-search 5 0 0)))
no-commands = refl
one-command : from (blind (insisting 0)) always-honest 5 0 (budget 1 9 9) ≡ begun ((one ∷ []) for 1 then no-command (at 5 0 1 1 true cut) (budget 0 8 9) 1 (passed (of-search 5 0 1)))
one-command = refl

no-rows : from (blind (insisting 0)) always-honest 5 0 (budget 9 0 9) ≡ begun (no-row (at 5 0 0 0 true cut) (budget 9 0 9) 1 (passed (of-search 5 0 0)))
no-rows = refl

-- Without a refusal to spend nothing is asked, also if all pages would be right.
no-refusals : from (blind (insisting 0)) always-honest 5 0 (budget 9 9 0) ≡ begun (no-refusal (at 5 0 0 0 true cut) (budget 9 9 0) 1 (passed (of-search 5 0 0)))
no-refusals = refl

-- The policy stops by itself, and a search without a further row by itself, too.
stops : from (λ _ _ → 0) always-honest 5 0 (budget 9 9 9) ≡ begun (no-grant (at 5 0 0 0 true cut) (budget 9 9 9) (passed (of-search 5 0 0)))
stops = refl
at-the-last : from (blind (insisting 0)) always-honest 5 3 (budget 0 0 0) ≡ begun (no-more-rows (at 5 3 0 3 false cut) (budget 0 0 0))
at-the-last = refl

------------------------------------------------------------------------
-- Grants that are too large

-- Two rows each time, with a budget for three: the second grant is cut to one. The page isn't short then.
is-cut : from (blind (insisting 1)) always-honest 5 0 (budget 9 3 1) ≡ begun ((one ∷ two ∷ []) for 2 then ((three ∷ []) for 1 then no-more-rows (at 5 0 3 3 false cut) (budget 7 0 1)))
is-cut = refl
-- With one for two rows, all is spent and a row is left.
one-left : from (blind (insisting 98)) always-honest 5 0 (budget 9 2 1) ≡ begun ((one ∷ two ∷ []) for 2 then no-row (at 5 0 2 2 true cut) (budget 8 0 1) 99 (passed (of-search 5 0 2)))
one-left = refl
-- What was asked for is spent, also if there are fewer rows.
short-last : from all-at-once always-honest 5 0 (budget 9 8 1) ≡ begun ((one ∷ two ∷ three ∷ []) for 8 then no-more-rows (at 5 0 8 3 false cut) (budget 8 0 1))
short-last = refl

------------------------------------------------------------------------
-- Refusals

-- `liar` denies the rows behind the first one. The first row stays, no row is spent, and commands are left.
again-and-again : from (blind (insisting 0)) (λ _ → liar) 5 0 (budget 9 9 3) ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 again (wrong-more to 1 again (wrong-more to 1 again no-refusal (at 5 0 1 1 true cut) (budget 5 8 0) 1 (refused wrong-more 1 (of-search 5 0 1))))))
again-and-again = refl
-- With fewer commands than refusals those end it.
or-by-commands : from (blind (insisting 0)) (λ _ → liar) 5 0 (budget 3 9 3) ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 again (wrong-more to 1 again no-command (at 5 0 1 1 true cut) (budget 0 8 1) 1 (refused wrong-more 1 (of-search 5 0 1)))))
or-by-commands = refl
-- A lie that is told once costs one refusal, and no row. All rows come with a budget for just three.
told-once : from (blind (insisting 0)) once 5 0 (budget 4 3 2) ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 again ((two ∷ []) for 1 then ((three ∷ []) for 1 then no-more-rows (at 5 0 3 3 false cut) (budget 0 0 1)))))
told-once = refl
-- With only one refusal it ends there, though the next page would be right.
one-is-too-few : from (blind (insisting 0)) once 5 0 (budget 4 3 1) ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 again no-refusal (at 5 0 1 1 true cut) (budget 2 2 0) 1 (refused wrong-more 1 (of-search 5 0 1))))
one-is-too-few = refl
-- CA33O's `halving` finds out that one row is given at most: two refusals, and three are left for the rest.
finds-out : from (blind (halving 4)) one-at-most 5 0 (budget 9 9 3) ≡ begun
  (too-short to 4 again (too-short to 2 again ((one ∷ []) for 1 then ((two ∷ []) for 1 then ((three ∷ []) for 1 then no-more-rows (at 5 0 3 3 false cut) (budget 4 6 1))))))
finds-out = refl

------------------------------------------------------------------------
-- A policy that sees the budgets

-- `careful` keeps one refusal.
keeps-one : from careful (λ _ → liar) 5 0 (budget 9 9 3) ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 again (wrong-more to 1 again no-grant (at 5 0 1 1 true cut) (budget 6 8 1) (refused wrong-more 1 (of-search 5 0 1)))))
keeps-one = refl

-- With enough of all it is CA33O's reader.
the-same : Begun → Adaptive.Begun
the-same (begun x)     = Adaptive.begun (forget x)
the-same (not-begun r) = Adaptive.not-begun r
as-in-CA33O : (the-same (from (blind doubling) always-honest 5 0 (budget 9 99 9)) ≡ Adaptive.from-zero doubling always-honest 0 4 4 2 5 0 9)
            × (the-same (from (blind (insisting 0)) (λ _ → liar) 5 0 (budget 4 4 4)) ≡ Adaptive.from-zero (insisting 0) (λ _ → liar) 0 4 4 2 5 0 4)
as-in-CA33O = refl , refl

------------------------------------------------------------------------
-- No row is left, and the search has ended

where-it-is : Begun → Maybe Standing
where-it-is (begun x)     = just (standing (reached x))
where-it-is (not-begun _) = nothing

-- With just enough rows. With one less, rows are left, also when the search has ended.
two-things : (where-it-is (from all-at-once always-honest 5 0 (budget 9 3 1)) ≡ just none-yet) × (where-it-is (from all-at-once always-honest 6 0 (budget 9 3 1)) ≡ just none-ever)
two-things = refl , refl
one-row-less : (where-it-is (from all-at-once always-honest 5 0 (budget 9 2 1)) ≡ just (rows-left cut)) × (where-it-is (from all-at-once always-honest 6 0 (budget 9 2 1)) ≡ just (rows-left exhausted))
one-row-less = refl , refl
-- `none-yet` with fuel 3, and with fuel 5 two more rows from there on
more-later : (from all-at-once always-honest 3 0 (budget 9 3 1) ≡ begun ((one ∷ []) for 3 then no-more-rows (at 3 0 3 1 false cut) (budget 8 0 1)))
           × (from all-at-once always-honest 5 1 (budget 9 3 1) ≡ begun ((two ∷ three ∷ []) for 3 then no-more-rows (at 5 1 3 3 false cut) (budget 8 0 1)))
more-later = refl , refl
