{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24A, the part that runs: CA23D's client behind a guard. A move gives up the session
-- and has to make all transitions up to the number again. If the credit doesn't cover them,
-- the client is lost for good. The guard declines such a move before anything is given up:
-- the client stays as it is, and pays nothing.
--
-- `declined` is a word of its own. It says that the credit doesn't cover the number, and
-- nothing of whether the search has that number: only `no-such-number` does.
--
-- There are two rules. Both decline a move from a ready session with too little credit.
--   when-ready   declines no other move
--   while-able   also declines one from a replay that the credit still covers. So a client
--                that can come to its number never loses that (CA24A.Right.still-able).
module CA24A.Declining where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Agda.Builtin.Nat using (_<_)
open import CA11J.RoundsStores using (Keeping)
open import CA23D.Limited

private variable
  A S : Set

data Rule : Set where
  when-ready while-able : Rule

data Seen (A : Set) : Set where
  passed   : Shown A → Seen A
  declined : (number credit : Nat) → Seen A

-- What is seen, the transitions charged, and the client afterwards. No record, as in CA23D.
data Guarded (A : Set) : Set where
  _charging_leaving_ : Seen A → Nat → Client A → Guarded A

-- Is there something to lose? r + 1 transitions are missing.
worth-keeping : Rule → (credit : Nat) → Standing A → Bool
worth-keeping _          C (ready _ _)       = true
worth-keeping when-ready C (replaying _ _ _) = false
worth-keeping while-able C (replaying _ r _) = r < C
worth-keeping _          C refused           = false

if-short : (short worth : Bool) → Bool
if-short true  worth = worth
if-short false _     = false

-- The number is the present one, new pages included.
declines : Rule → Event → Client A → Bool
declines ρ (move-to _) (client T C z) = if-short (C < T) (worth-keeping ρ C z)
declines ρ _           _              = false

unmoved : Client A → Guarded A
unmoved c@(client T C _) = declined T C charging 0 leaving c

let-through : Step A → Guarded A
let-through (o costing n then c) = passed o charging n leaving c

module _ (ρ : Rule) (build : S → Tree A) (first : Nat) (s : S) where

  guard : Bool → Event → Client A → Guarded A
  guard true  e c = unmoved c
  guard false e c = let-through (step build first s e c)

  guarded : Event → Client A → Guarded A
  guarded e c = guard (declines ρ e c) e c

  -- What is seen for each event with its charge, as soon as it is there.
  see-all  : List Event → Client A → List (Seen A × Nat)
  see-then : List Event → Guarded A → List (Seen A × Nat)
  see-all []       c = []
  see-all (e ∷ es) c = see-then es (guarded e c)
  see-then es (o charging n leaving c) = (o , n) ∷ see-all es c
