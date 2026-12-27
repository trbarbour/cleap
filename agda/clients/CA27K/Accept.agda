{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K, what computes: a client that receives answers over a line that can lose, repeat
-- and reorder replies. A reply names its query, the number of answers it starts after, and the
-- limit of fuel it was made for. The client hands new rows on and keeps none of them: between
-- two replies it holds two numbers and a status.
module CA27K.Accept where

open import Kics.Base
open import Kics.Runtime using (Status; cut)
open import CA13D.Arithmetic using (_-_; _≤ᵇ_)
open import CA13D.General using (size)
open import CA25M.Updates using (skip)

-- `rows` are the answers under `limit`, without the first `start`; `ends` is the status there.
data Message (Query Row : Set) : Set where
  message : (about : Query) (start limit : Nat) (rows : List Row) (ends : Status) → Message Query Row

-- `count` answers were handed on. They are all under every limit below `below`, which is 0
-- before the first reply.
data Mark : Set where
  mark : (count below : Nat) (ends : Status) → Mark

nothing-yet : Mark
nothing-yet = mark 0 0 cut

data Verdict : Set where
  taken   : Verdict      -- the rows are the next ones
  other   : Verdict      -- of another query
  stale   : Verdict      -- for a limit that is known already
  gap     : Verdict      -- rows before these are missing
  partly : Verdict      -- some of the rows are here already

-- What to do if a reply for a new limit begins with rows that are here already: refuse it, or
-- pass over those rows.
data Rule : Set where
  strict trimming : Rule

-- The mark after a reply, what was decided, and the rows to hand on
data Step (Row : Set) : Set where
  step : Mark → Verdict → List Row → Step Row

module _ {Query Row : Set} (same : Query → Query → Bool) (rule : Rule) (q : Query) where

  accept  : Mark → Message Query Row → Step Row
  if-same : Bool → Mark → Nat → Nat → List Row → Status → Step Row
  if-new  : Bool → Mark → Nat → Nat → List Row → Status → Step Row
  if-near : Bool → Mark → Nat → Nat → List Row → Status → Step Row
  if-over : Rule → Bool → Mark → Nat → Nat → List Row → Status → Step Row
  take    : Nat → Nat → List Row → Status → Step Row

  accept m (message q′ start limit vs s) = if-same (same q q′) m start limit vs s
  if-same false m start limit vs s = step m other []
  if-same true  (mark n k z) start limit vs s = if-new (k ≤ᵇ limit) (mark n k z) start limit vs s
  if-new false m start limit vs s = step m stale []
  if-new true  (mark n k z) start limit vs s = if-near (start ≤ᵇ n) (mark n k z) start limit vs s
  if-near false m start limit vs s = step m gap []
  if-near true  (mark n k z) start limit vs s = if-over rule (n ≤ᵇ start) (mark n k z) start limit vs s
  if-over strict   false m            start limit vs s = step m partly []
  if-over strict   true  (mark n k z) start limit vs s = take n limit vs s
  if-over trimming _     (mark n k z) start limit vs s = take n limit (skip (n - start) vs) s
  take n limit new s = step (mark (n + size new) (suc limit) s) taken new

  -- One reply after the other
  heard : Mark → List (Message Query Row) → List (Step Row)
  then  : Step Row → List (Message Query Row) → List (Step Row)
  heard m []       = []
  heard m (r ∷ rs) = then (accept m r) rs
  then (step m d vs) rs = step m d vs ∷ heard m rs

module _ {Row : Set} where

  handed : List (Step Row) → List Row
  handed []                  = []
  handed (step _ _ vs ∷ ws) = vs ++ handed ws

  last : Mark → List (Step Row) → Mark
  last m []                = m
  last _ (step m _ _ ∷ ws) = last m ws

counted-to : Mark → Nat
counted-to (mark n _ _) = n

known : Mark → Nat
known (mark _ k _) = k

ending : Mark → Status
ending (mark _ _ s) = s
