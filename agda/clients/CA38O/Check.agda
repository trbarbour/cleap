{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38O, what computes: whether a line may be read at all, before any number is made of it.
--
-- A line comes as character codes: a word for the task, and then numerals with one blank before each. There are two
-- limits. The line has at most `longest` characters, and no numeral has more than `most` digits, not counting the
-- zeros in front of it. The check goes through the line once. It looks at one character more than is allowed at most,
-- and only counts down.
--
--   too-long           what comes behind the limit isn't looked at, and so nothing is said about the line
--   malformed          some numeral has no digit, or something else in it. No limit helps
--   too-many-digits    all numerals are right, and one has too many digits
module CA38O.Check where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA21D.Reading using (digit)
open import CA35O.Meter using (is-zero)
open import CA37O.Bounded using (after)

data Verdict : Set where
  fine too-long malformed too-many-digits : Verdict

-- Where in a numeral the check is
data Place : Set where
  fresh : Place               -- no character of it was seen
  zeros : Place               -- only zeros
  more  : (left : Nat) → Place    -- so many digits may come
  full  : Place               -- there was one too many

data State : Set where
  in-task : State
  wrong   : State
  reading : (some-full : Bool) → Place → State        -- and whether an earlier numeral had too many digits

blank : Nat → Bool
blank c = c == 32

is-full : Place → Bool
is-full full = true
is-full _    = false

either : Bool → Bool → Bool
either true  _ = true
either false b = b

module _ (most : Nat) where

  first-digit : Nat → Place
  first-digit zero    = full
  first-digit (suc k) = more k

  next-place : Place → (digit : Nat) → Place
  next-place fresh          zero    = zeros
  next-place fresh          (suc _) = first-digit most
  next-place zeros          zero    = zeros
  next-place zeros          (suc _) = first-digit most
  next-place (more zero)    _       = full
  next-place (more (suc k)) _       = more k
  next-place full           _       = full

  ended : Bool → Place → State
  ended m fresh = wrong
  ended m p     = reading (either m (is-full p)) fresh

  within : Bool → Place → Maybe Nat → State
  within m p nothing  = wrong
  within m p (just d) = reading m (next-place p d)

  step : State → Nat → State
  step wrong         c = wrong
  step in-task       c = by (blank c)
    where
    by : Bool → State
    by true  = reading false fresh
    by false = in-task
  step (reading m p) c = by (blank c)
    where
    by : Bool → State
    by true  = ended m p
    by false = within m p (digit c)

  counted : Bool → Verdict
  counted true  = too-many-digits
  counted false = fine

  ending : State → Verdict
  ending in-task           = fine
  ending wrong             = malformed
  ending (reading m fresh) = malformed
  ending (reading m p)     = counted (either m (is-full p))

  -- To ask for this works a state out. Otherwise the client would keep the whole line until its end.
  known : State → Bool
  known in-task                    = true
  known wrong                      = true
  known (reading true  (more k))   = is-zero k
  known (reading false (more k))   = is-zero k
  known (reading true  _)          = true
  known (reading false _)          = true

  run  : (longest : Nat) → State → List Nat → Verdict
  then : (longest : Nat) → State → List Nat → Verdict
  run l       s []       = ending s
  run zero    s (c ∷ cs) = too-long
  run (suc l) s (c ∷ cs) = then l (step s c) cs
  then l s cs = after (known s) (run l s cs)

check : (longest most : Nat) → List Nat → Verdict
check longest most cs = run most longest in-task cs
