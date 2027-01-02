{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, to go on with a saved search from its transcript: the characters of all that its
-- processes displayed, up to the last stop. `recover` reads the complete lines (CA38J), and gives the
-- number that CA38I.Resume asks for. Nobody types a number.
--
-- The caller supplies the query, the first limit, the old layout and the layout of the screen. What
-- the transcript can say against them is looked at (`walk`):
--
--   a page is at least as many transitions after the last number as it has rows;
--   a text is the one that this search has at the last number, in this layout.
--
-- `layout-named` finds the layout, if there is any text. CA38T.Recorded proves that a true transcript
-- is always accepted, and CA38T.Checked what an accepted one can be. CA38T.Controls has wrong ones
-- that are accepted.
module CA38T.Recover where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol; same)
open import CA22M.Client using (Shown; answered; there; missing; no-such-number)
open import CA36I.Envelope
open import CA36I.Layouts using (Layout; Row)
open import CA37T.Owner using (place)
open import CA38J.Lines

data Trouble : Set where
  not-a-line : List Char → Trouble                  -- complete, but no program of CA37T writes it
  too-small  : (before number : Nat) → Trouble      -- the number of a page with more rows than transitions
  other-text : (at : Nat) → List Symbol → Trouble   -- of another search, layout or number

data Recovered : Set where
  goes-on  : (kept : List Said) (rest : List Char) (number : Nat) → Recovered     -- the rest isn't a line
  stops-at : Trouble → Recovered

data Walked : Set where
  up-to : Nat → Walked
  bad   : Trouble → Walked

either-one : Bool → Bool → Bool
either-one true  _ = true
either-one false b = b

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old l : Layout) where

  its-own : Nat → List Symbol → Bool
  its-own n t = either-one (same t (seal l (place R q first old n))) (same-layout old l && same t (place R q first old n))

  walk : Nat → List Said → Walked
  walk n []                            = up-to n
  walk n (line (answered vs m w) ∷ ss) = by (n + length vs < suc m)
    module Page where
    by : Bool → Walked
    by true  = walk m ss
    by false = bad (too-small n m)
  walk n (line there ∷ ss)             = walk n ss
  walk n (line (missing _) ∷ ss)       = walk n ss
  walk n (line no-such-number ∷ ss)    = walk n ss
  walk n (text t ∷ ss)                 = by (its-own n t)
    module Text where
    by : Bool → Walked
    by true  = walk n ss
    by false = bad (other-text n t)
  walk n (remark _ ∷ ss)               = walk n ss

  after-walk : List Said → List Char → Walked → Recovered
  after-walk ss rest (up-to n) = goes-on ss rest n
  after-walk ss rest (bad why) = stops-at why

  checked : Found → Recovered
  checked (found ss (unfinished rest)) = after-walk ss rest (walk 0 ss)
  checked (found ss (malformed w))     = stops-at (not-a-line w)

  recover : List Char → Recovered
  recover cs = checked (read-all l cs)

------------------------------------------------------------------------
-- The layout that the first text names. A text is written in the same way in every layout.

layout-of-text : (old : Layout) → Seen → Maybe Layout
layout-of-text old (sealed l _)   = just l
layout-of-text old untagged       = just old
layout-of-text old other-version  = nothing
layout-of-text old unknown-layout = nothing

first-text : (old : Layout) → List (List Char) → Maybe Layout
first-text old []       = nothing
first-text old (w ∷ ws) = by (read-line old w)
  module First-text where
  by : Maybe Said → Maybe Layout
  by (just (text t))   = layout-of-text old (look t)
  by (just (line _))   = first-text old ws
  by (just (remark _)) = first-text old ws
  by nothing           = first-text old ws

layout-named : (old : Layout) → List Char → Maybe Layout
layout-named old cs = first-text old (fst (in-lines cs))
