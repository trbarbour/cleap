{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, the part that runs. A page stops at so many answers or at so many transitions, whichever comes
-- first. Where that is depends on the search, so the credit that a list of pages needs does, too.
--
--   `recorded`   what a search does in its next transitions: which of them give an answer;
--   `stops`      how many transitions each page makes along such a trace;
--   `replay-for` the credit for these pages with a text at T, if the trace from T on is known;
--   `replay-any` the credit that is enough whatever the trace is.
module CA35M.Traces where

open import Kics.Base
open import CA11J.Rounds using (Request; _answers-within_; Session)
open import CA20I.Counting using (Reply; reply; more-counted)
open import CA25M.Updates using (skip)
open import CA34M.Schedules using (replay)

-- One entry for each transition: did it give an answer?
Trace : Set
Trace = List Bool

-- After so many answers, so many transitions, or the end of the trace.
stop-at : (wanted quota : Nat) → Trace → Nat
stop-at zero    n       bs           = 0
stop-at (suc k) zero    bs           = 0
stop-at (suc k) (suc n) []           = 0
stop-at (suc k) (suc n) (true ∷ bs)  = suc (stop-at k n bs)
stop-at (suc k) (suc n) (false ∷ bs) = suc (stop-at (suc k) n bs)

stop : Request → Trace → Nat
stop (k answers-within n) = stop-at k n

stops : Trace → List Request → List Nat
stops bs []       = []
stops bs (r ∷ rs) = after (stop r bs)
  where
  after : Nat → List Nat
  after u = u ∷ stops (skip u bs) rs

caps : List Request → List Nat
caps []       = []
caps (r ∷ rs) = Request.quota r ∷ caps rs

replay-for : (T : Nat) → Trace → List Request → Nat
replay-for T bs rs = replay T (stops bs rs)

replay-any : (T : Nat) → List Request → Nat
replay-any T rs = replay T (caps rs)

-- At most m transitions of a search, each asked for by itself. Nothing comes after the end.
some : {A : Set} → List A → Bool
some []      = false
some (_ ∷ _) = true

recorded    : {A : Set} → (m : Nat) → Session A → Trace
recorded-on : {A : Set} → (m : Nat) → Reply A → Trace
recorded zero    s = []
recorded (suc m) s = recorded-on m (more-counted (1 answers-within 1) s)
recorded-on m (reply vs s zero)    = []
recorded-on m (reply vs s (suc _)) = some vs ∷ recorded m s
