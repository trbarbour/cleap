{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24B, a compiled client. A line of its input is
--
--   <client><store><tree> <n> <first> <allowance> <calls> <number>
--
-- a stored number for the search by rounds of that tree from the limit `first`, to be
-- checked in at most so many calls, each with that allowance. What it prints is what
-- CA23B.Program prints: the verdict, the number of calls, and after a success one answer
-- and the status.
--
--   client  s  CA24B's `go-on`
--           q  CA11J's counted requests. Each asks for as many answers as its quota, and
--              its answers are dropped when it returns
--           c  `clamped`. Wrong on purpose: it may take a number that is too large
--           t  `on-holding`. Wrong on purpose: right verdicts, but it keeps the tree. If a
--              number is refused, it says what a check of 0 would, so the tree isn't idle
--   store   l  list          c  compressed paths
--   tree    h, c, k  those of CA23B.Program
--
-- No proof is imported.
module CA24B.Program where

open import Kics.Base
open import Kics.Runtime using (Tree; Status)
open import Agda.Builtin.Nat using (_-_; _<_)
open import Asking using (number; last; _&_)
open import CA10F.Program using (showStatus)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; more-in; state-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in)
open import CA21D.Checking using (smaller)
open import CA23B.Program using (Talk; says; at-pause; values; ended; tree)
open import CA24B.Checking
open import CA24B.Wrong
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

module _ {h : Keeping} {first : Nat} {t : Tree Nat} {T : Nat} where

  page : SessionIn h Nat → String
  page x = shown (more-in h (1 answers-within 9) x)
    where
    shown : List Nat × SessionIn h Nat → String
    shown (vs , y) = "success " & values vs & showStatus (state-in h y)

  -- At most so many calls. Each result goes to a function as its argument.
  calling : (Verified h first t T → Verified h first t T) → (calls so-far : Nat) → Verified h first t T → Talk
  calling call k       n (success x)     = ended (page x) n
  calling call k       n invalid         = ended "invalid" n
  calling call zero    n (pending _ _)   = ended "pending" n
  calling call (suc k) n v@(pending _ _) = at-pause (calling call k (suc n) (call v))

  -- As many transitions as were asked for, or the search was over before.
  chunk : Nat → Verified h first t T → Verified h first t T
  chunk w (pending r x) = by (smaller w (suc r))
    where
    after : (n : Nat) → ReplyIn h Nat → Verified h first t T
    after n (reply-in _ y m) = when (m < n)
      where
      when : Bool → Verified h first t T
      when true  = invalid
      when false = settle (suc r - n) y
    by : Nat → Verified h first t T
    by n = after n (more-counted-in h (n answers-within n) x)
  chunk w v = v

  holding : (w calls so-far : Nat) → Holding h first t T → Talk
  holding w k       n (success x or-again _)       = ended (page x) n
  holding w k       n (invalid or-again again)     = ended (told (again tt)) n
    where
    told : Verified h first t T → String
    told (success _)   = "success"
    told invalid       = "invalid at once"
    told (pending _ _) = "invalid"
  holding w zero    n (pending _ _ or-again _)     = ended "pending" n
  holding w (suc k) n v@(pending _ _ or-again _)   = at-pause (holding w k (suc n) (on-holding w v))

checking : Char → (h : Keeping) (first : Nat) → Tree Nat → (T w calls : Nat) → Maybe Talk
checking 's' h first t T w k = just (calling (go-on w) k 0 (begin h first t T))
checking 'q' h first t T w k = just (calling (chunk w) k 0 (begin h first t T))
checking 'c' h first t T w k = just (calling (clamped w) k 0 (begin h first t T))
checking 't' h first t T w k = just (holding w k 0 (begin-holding h first t T))
checking _   h first t T w k = nothing

store : Char → Maybe Keeping
store 'l' = just list
store 'c' = just compressed
store _   = nothing

talk : String → Talk
talk input = read (primStringToList input)
  where
  none : Talk
  none = says "not a request\n"

  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero       cs = nothing
  numbers (suc zero) cs with last cs
  ... | just n  = just (n ∷ [])
  ... | nothing = nothing
  numbers (suc m) cs with number cs
  ... | just (n , ' ' ∷ ds) = after (numbers m ds)
    where
    after : Maybe (List Nat) → Maybe (List Nat)
    after (just ns) = just (n ∷ ns)
    after nothing   = nothing
  ... | _ = nothing

  or-none : Maybe Talk → Talk
  or-none (just k) = k
  or-none nothing  = none

  go : Char → Maybe Keeping → Maybe (Nat → Tree Nat) → Maybe (List Nat) → Talk
  go c (just h) (just t) (just (n ∷ first ∷ w ∷ k ∷ T ∷ [])) = or-none (checking c h first (t n) T w k)
  go _ _        _        _                                   = none

  read : List Char → Talk
  read (c ∷ h ∷ x ∷ ' ' ∷ cs) = go c (store h) (tree x) (numbers 5 cs)
  read _                      = none
