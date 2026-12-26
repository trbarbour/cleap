{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23B, a compiled client. A line of its input is
--
--   <client><tree> <n> <first> <allowance> <calls> <number>
--
-- a stored number for the search by rounds of that tree from the limit `first`, to be
-- checked in at most so many calls, each with that allowance. It prints the verdict and how
-- many calls it made. After a success it asks for one answer within 9 at the place, and
-- prints that and the status. No client prints an answer from before the place.
--
--   client  s  CA23B's `go-on`, which keeps no answer
--           k  CA21D's `continue`, which holds all answers so far
--           q  counted requests (CA20I). Each asks for as many answers as its quota, and
--              its answers are dropped when it returns
--           c  `clamped`. Wrong on purpose: it may take a number that is too large
--           a  begins again at each call, with the allowances so far together. Wrong on
--              purpose: its verdicts are right, and its work isn't bounded
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           k  a complete tree of height n, whose answers are computed and all differ (CA17D.Workloads)
--
-- What it says is a `Talk`, so that a driver can look at the memory at each pause.
-- No proof is imported.
module CA23B.Program where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import Asking using (number; last; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11J.Rounds
open import CA20I.Counting using (Reply; reply; more-counted)
open import CA21D.Checking as Kept using (Checked; success; invalid; pending; smaller; continue; start)
open import CA23B.Forgetful using (Halted; _left-at_; Verified; success; invalid; pending; settle; go-on; begin)
open import CA23B.Clamped using (clamped)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

data Talk : Set where
  says     : String → Talk
  at-pause : Talk → Talk          -- what follows holds the pause

values : List Nat → String
values []       = ""
values (v ∷ vs) = primShowNat v & " " & values vs

page : Session Nat → String
page x = shown (more (1 answers-within 9) x)
  where
  shown : List Nat × Session Nat → String
  shown (vs , y) = "success " & values vs & showStatus (state-of y)

ended : String → Nat → Talk
ended what n = says (what & "; calls " & primShowNat n & "\n")

module _ {first : Nat} {t : Tree Nat} {T : Nat} where

  -- At most so many calls. Each result goes to a function as its argument.
  calling : (Verified first t T → Verified first t T) → (calls so-far : Nat) → Verified first t T → Talk
  calling call k       n (success x)   = ended (page x) n
  calling call k       n invalid       = ended "invalid" n
  calling call zero    n (pending _)   = ended "pending" n
  calling call (suc k) n v@(pending _) = at-pause (calling call k (suc n) (call v))

  calling-kept : (Checked first t T → Checked first t T) → (calls so-far : Nat) → Checked first t T → Talk
  calling-kept call k       n (success (_ , x)) = ended (page x) n
  calling-kept call k       n invalid           = ended "invalid" n
  calling-kept call zero    n (pending _)       = ended "pending" n
  calling-kept call (suc k) n v@(pending _)     = at-pause (calling-kept call k (suc n) (call v))

  -- As many transitions as were asked for, or the search was over before.
  chunk : Nat → Verified first t T → Verified first t T
  chunk w (pending (r left-at x)) = by (smaller w (suc r))
    where
    after : (n : Nat) → Reply Nat → Verified first t T
    after n (reply _ y m) = when (m < n)
      where
      when : Bool → Verified first t T
      when true  = invalid
      when false = settle (suc r - n) y
    by : Nat → Verified first t T
    by n = after n (more-counted (n answers-within n) x)
  chunk w v = v

  again : (w calls so-far allowed : Nat) → Verified first t T → Talk
  again w k       n allowed (success x) = ended (page x) n
  again w k       n allowed invalid     = ended "invalid" n
  again w zero    n allowed (pending _) = ended "pending" n
  again w (suc k) n allowed (pending _) = at-pause (again w k (suc n) (w + allowed) (go-on (w + allowed) (begin first t T)))

checking : Char → (first : Nat) → Tree Nat → (T w calls : Nat) → Maybe Talk
checking 's' first t T w k = just (calling (go-on w) k 0 (begin first t T))
checking 'k' first t T w k = just (calling-kept (continue w) k 0 (start first t T))
checking 'q' first t T w k = just (calling (chunk w) k 0 (begin first t T))
checking 'c' first t T w k = just (calling (clamped w) k 0 (begin first t T))
checking 'a' first t T w k = just (again w k 0 0 (begin first t T))
checking _   first t T w k = nothing

tree : Char → Maybe (Nat → Tree Nat)
tree 'h' = just (λ n → hidden n 40 [])
tree 'c' = just (λ n → flood n [])
tree 'k' = just (λ n → broom 0 (close n))
tree _   = nothing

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

  go : Char → Maybe (Nat → Tree Nat) → Maybe (List Nat) → Talk
  go c (just t) (just (n ∷ first ∷ w ∷ k ∷ T ∷ [])) = or-none (checking c first (t n) T w k)
  go _ _        _                                   = none

  read : List Char → Talk
  read (c ∷ x ∷ ' ' ∷ cs) = go c (tree x) (numbers 5 cs)
  read _                  = none
