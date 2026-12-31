{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, the part that runs: the credit for a list of pages if only the beginning of a search's trace is
-- known, and perhaps where the search ends.
--
-- What isn't known is taken to have no answers. That is the worst that can come (CA36M.Worst). The silent
-- transitions aren't written down, so the work here is one step for each known entry and for each page.
module CA36M.Partial where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request ; _answers-within_)
open import CA21D.Checking using (smaller)
open import CA34M.Schedules using (replay)
open import CA35M.Traces using (Trace)

-- The first entries, and how many come behind them if that is known
record Known : Set where
  constructor known
  field
    entries : Trace
    rest    : Maybe Nat

-- With the end as a number of transitions from the beginning of the trace on. It can't be before the last
-- known entry.
from-end : Trace → (end : Maybe Nat) → Maybe Known
from-end bs nothing  = just (known bs nothing)
from-end bs (just e) = by (e < length bs)
  where
  by : Bool → Maybe Known
  by true  = nothing
  by false = just (known bs (just (e - length bs)))

at-most : Maybe Nat → Nat → Nat
at-most nothing  n = n
at-most (just a) n = smaller n a

fewer : Maybe Nat → Nat → Maybe Nat
fewer nothing  u = nothing
fewer (just a) u = just (a - u)

-- Where a page stops at the latest
stop-in-known : (wanted quota : Nat) → Trace → (rest : Maybe Nat) → Nat
stop-in-known zero    n       bs           a = 0
stop-in-known (suc k) zero    bs           a = 0
stop-in-known (suc k) (suc n) []           a = at-most a (suc n)
stop-in-known (suc k) (suc n) (true ∷ bs)  a = suc (stop-in-known k n bs a)
stop-in-known (suc k) (suc n) (false ∷ bs) a = suc (stop-in-known (suc k) n bs a)

behind : (u : Nat) → Trace → (rest : Maybe Nat) → Known
behind zero    bs       a = known bs a
behind (suc u) []       a = known [] (fewer a (suc u))
behind (suc u) (_ ∷ bs) a = behind u bs a

planned : Known → List Request → List Nat
planned K                []                           = []
planned (known bs a) ((k answers-within n) ∷ rs) = after (stop-in-known k n bs a)
  where
  after : Nat → List Nat
  after u = u ∷ planned (behind u bs a) rs

-- The credit
replay-known : (T : Nat) → Known → List Request → Nat
replay-known T K rs = replay T (planned K rs)

planned-by : (T : Nat) → List Request → Maybe Known → Maybe Nat
planned-by T rs (just K) = just (replay-known T K rs)
planned-by T rs nothing  = nothing

-- `nothing` if the end is before the last known entry
reserve : (T : Nat) → Trace → (end : Maybe Nat) → List Request → Maybe Nat
reserve T bs end rs = planned-by T rs (from-end bs end)

------------------------------------------------------------------------
-- What the known entries cost

-- To record j entries from T on takes the replay to T and j transitions more. That is what is paid before
-- the plan is made, and none of it is credit of the desk.
to-record : (T : Nat) → Trace → Nat
to-record T bs = T + length bs
