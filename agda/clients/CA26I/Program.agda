{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, a compiled client. A line of its input is
--
--   <client><store><tree> <n> <first> <N> <k> <L>
--
-- where does the search by rounds of that tree, from the limit `first` and the stored number
-- N, give its k-th answer? At most L transitions after N count. Clients:
--
--   p   `locate`, each probe from one session that is kept
--   r   `locate`, and each probe begins with the number N again
--   s   `keep-on`: goes on with the session, one transition at a time
--   c   one counted request, for a caller that may see its cost
--   x   wrong on purpose: `exactly`, which asks for as many answers as transitions
--
--   store   l  list          c  compressed paths
--   tree    h, c, k  those of CA23B.Program
--
-- No proof is imported.
module CA26I.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; last; _&_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in; resume-at)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA23B.Program using (tree)
open import CA26I.Probing
open import CA26I.Wrong using (exactly)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

place : Maybe Nat → String
place (just e) = "at " & primShowNat e
place nothing  = "absent"

shown : Tally (Maybe Nat) → String
shown (tally e p m) = place e & " | " & primShowNat p & " | " & primShowNat m & "\n"

module _ {A : Set} (h : Keeping) (first : Nat) (t : Tree A) (N : Nat) where

  -- Each probe opens the search again. What that makes is counted too.
  reopening : (k : Nat) → Caller (Maybe Nat) → (probes made : Nat) → Tally (Maybe Nat)
  reopening k (done r)   p m = tally r p m
  reopening k (look w c) p m = on (more-counted-in h (k answers-within w) (resume-at h first t N))
    where
    on : ReplyIn h A → Tally (Maybe Nat)
    on (reply-in vs _ n) = reopening k (c (length vs)) (suc p) (m + (N + n))

  each-its-own : SessionIn h A → Caller (Maybe Nat) → (probes made : Nat) → Tally (Maybe Nat)
  each-its-own x (done r)   p m = tally r p m
  each-its-own x (look w c) p m = on (more-counted-in h (w answers-within w) x)
    where
    on : ReplyIn h A → Tally (Maybe Nat)
    on (reply-in vs _ n) = each-its-own x (c (length vs)) (suc p) (m + n)

  by-cost : (k L : Nat) → String
  by-cost k L = on (more-counted-in h (k answers-within L) (resume-at h first t N))
    where
    found : Bool → Nat → Maybe Nat
    found true  n = just n
    found false n = nothing
    on : ReplyIn h A → String
    on (reply-in vs _ n) = shown (tally (found (k ≤ᵇ length vs) n) 1 n)

  client : Char → (k L : Nat) → Maybe String
  client 'p' k L = just (shown (probing h k (resume-at h first t N) (locate k L) 0 0))
  client 'r' k L = just (shown (reopening k (locate k L) 0 0))
  client 's' k L = just (place (keep-on h k L (resume-at h first t N)) & "\n")
  client 'c' k L = just (by-cost k L)
  client 'x' k L = just (shown (each-its-own (resume-at h first t N) (exactly k L) 0 0))
  client _   k L = nothing

store : Char → Maybe Keeping
store 'l' = just list
store 'c' = just compressed
store _   = nothing

program : String → String
program input = read (primStringToList input)
  where
  none : String
  none = "not a request\n"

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

  or-none : Maybe String → String
  or-none (just s) = s
  or-none nothing  = none

  go : Char → Maybe Keeping → Maybe (Nat → Tree Nat) → Maybe (List Nat) → String
  go c (just h) (just t) (just (n ∷ first ∷ N ∷ k ∷ L ∷ [])) = or-none (client h first (t n) N c k L)
  go _ _        _        _                                   = none

  read : List Char → String
  read (c ∷ h ∷ x ∷ ' ' ∷ cs) = go c (store h) (tree x) (numbers 5 cs)
  read _                      = none
