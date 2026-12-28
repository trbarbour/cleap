{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N, EXECUTABLE SUPPORT: what the compiled comparison prints for a sequence of calls.
-- It imports Agda.Builtin.Strict through CA29M's program, so no module of the verified core may
-- import it. The first line has the two limits of the shelf: `<summaries> <keys>`. Every other
-- line is a call: `<prepare><query><before><demand> <p> <n> <places> <work> <work for keys>`.
--
--   prepare  k  keep nothing    a  find the keys at once    f  find them for later
--   query, before, p, n         CA29M's. The query and p are the NAME of the second tree.
--   demand   s 1                status and sums, of all pairs or of the first one
--            o h t              CA29M's, and before them what the shelf did: `hit` or `miss`, the visits
--                               for keys, and the summaries and keys on the shelf after the call
module CA31N.Program where

open import Kics.Base
open import Kics.Bag using (Discrete ; _≟_)
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA12D.Program using (lines)
open import CA13A.Stream using (Stream ; decode)
open import CA13I.Replay using (Trace)
open import CA23R.Routes using (tracing)
open import CA29M.Program using (trees ; pairs-only ; first-one ; sums ; add-up ; shown ; noted ; with-traces ; before ; refusal) renaming (summary to heights)
open import CA29M.Scoped using (Event ; only)
open import CA31N.Shelf
open import Agda.Builtin.Char using (Char ; primCharEquality)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

------------------------------------------------------------------------
-- The names and what they mean

Name : Set
Name = Nat × Nat

queries : List Char
queries = 'l' ∷ 'c' ∷ 't' ∷ 'e' ∷ 'r' ∷ 'd' ∷ 'n' ∷ 'y' ∷ 'o' ∷ 'z' ∷ []

both-trees : Name → Maybe (Tree Nat × Tree Nat)
both-trees (k , p) = at k queries
  where
  at : Nat → List Char → Maybe (Tree Nat × Tree Nat)
  at _       []       = nothing
  at zero    (c ∷ _)  = trees c p
  at (suc k) (_ ∷ cs) = at k cs

named : Name → Tree Nat
named l = second (both-trees l)
  where
  second : Maybe (Tree Nat × Tree Nat) → Tree Nat
  second (just (_ , u)) = u
  second nothing        = fail

same-name : Discrete Name
same-name = both-the-same _≟_ _≟_

place-of : Char → List Char → Maybe Nat
place-of c []       = nothing
place-of c (d ∷ ds) = if-this (primCharEquality c d) (place-of c ds)
  where
  if-this : Bool → Maybe Nat → Maybe Nat
  if-this true  _        = just 0
  if-this false (just k) = just (suc k)
  if-this false nothing  = nothing

------------------------------------------------------------------------
-- One sequence

module Running (m : Limits) where
  open Calls {A = Nat} same-name named tracing m public

  data Demand : Set where
    all-sums first-sums the-notes the-heights the-traces : Demand

  Told : Set
  Told = Stream (Event (Trace (Nat × Nat)))

  -- Nothing of the shelf is printed with the sums. So keys for later aren't looked for before the reply is out.
  printed : Demand → Reply × Shelf → String
  printed d (r , S) = by d (Reply.stream r)
    where
    about-the-shelf : String
    about-the-shelf = hit (Reply.from-shelf r) & " " & primShowNat (Reply.prepared r) & " " & primShowNat (count S) & " " & primShowNat (all-keys-on S) & " | "
      where
      hit : Bool → String
      hit true  = "hit"
      hit false = "miss"
    by : Demand → Told → String
    by all-sums    s = shown (add-up (pairs-only s) (sums exhausted 0 0 0))
    by first-sums  s = shown (add-up (first-one (pairs-only s)) (sums exhausted 0 0 0))
    by the-notes   s = about-the-shelf & noted s
    by the-heights s = about-the-shelf & heights s
    by the-traces  s = about-the-shelf & with-traces (decode (only s))

  all-printed : List Demand → List (Reply × Shelf) → String
  all-printed (d ∷ ds) (r ∷ rs) = printed d r & all-printed ds rs
  all-printed _        _        = ""

  demand : Char → Maybe Demand
  demand 's' = just all-sums
  demand '1' = just first-sums
  demand 'o' = just the-notes
  demand 'h' = just the-heights
  demand 't' = just the-traces
  demand _   = nothing

  preparing : Char → Nat → Maybe Prepare
  preparing 'k' w = just nothing-kept
  preparing 'a' w = just (at-once w)
  preparing 'f' w = just (for-later w)
  preparing _   w = nothing

------------------------------------------------------------------------
-- Requests

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs = one-more (last cs)
  where
  one-more : Maybe Nat → Maybe (List Nat)
  one-more (just n) = just (n ∷ [])
  one-more nothing  = nothing
numbers (suc k) cs = one-of (number cs)
  where
  put-first : Nat → Maybe (List Nat) → Maybe (List Nat)
  put-first n (just ns) = just (n ∷ ns)
  put-first n nothing   = nothing
  one-of : Maybe (Nat × List Char) → Maybe (List Nat)
  one-of (just (n , ' ' ∷ ds)) = put-first n (numbers k ds)
  one-of _                     = nothing

module Reading (m : Limits) where
  open Running m

  a-call : Maybe Prepare → Maybe Demand → Maybe Name → Char → (n l w : Nat) → Maybe (Call × Demand)
  a-call (just y) (just d) (just x) b n l w = with-trees (both-trees x)
    where
    with-decisions : Tree Nat → Maybe Decisions → Maybe (Call × Demand)
    with-decisions t (just δ) = just (call (label x n δ) l w y t , d)
    with-decisions t nothing  = nothing
    with-trees : Maybe (Tree Nat × Tree Nat) → Maybe (Call × Demand)
    with-trees (just (t , _)) = with-decisions t (before b t)
    with-trees nothing        = nothing
  a-call _ _ _ _ _ _ _ = nothing

  line : List Char → Maybe (Call × Demand)
  line (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) = by (numbers 4 cs)
    where
    a-name : Maybe Nat → Nat → Maybe Name
    a-name (just k) p = just (k , p)
    a-name nothing  p = nothing
    by : Maybe (List Nat) → Maybe (Call × Demand)
    by (just (p ∷ n ∷ l ∷ w ∷ v ∷ [])) = a-call (preparing e v) (demand d) (a-name (place-of q queries) p) b n l w
    by _                               = nothing
  line _ = nothing

  -- All calls are read before the first one is made. An empty line says nothing.
  calls : List (List Char) → Maybe (List Call × List Demand)
  calls []         = just ([] , [])
  calls ([] ∷ ls)  = calls ls
  calls (l ∷ ls)   = put-first (line l) (calls ls)
    where
    put-first : Maybe (Call × Demand) → Maybe (List Call × List Demand) → Maybe (List Call × List Demand)
    put-first (just (c , d)) (just (cs , ds)) = just (c ∷ cs , d ∷ ds)
    put-first _              _                = nothing

  run-all : Maybe (List Call × List Demand) → String
  run-all (just (cs , ds)) = all-printed ds (session cs [])
  run-all nothing          = refusal

program : String → String
program input = start (lines (primStringToList input))
  where
  with-limits : Maybe (List Nat) → List (List Char) → String
  with-limits (just (most ∷ room ∷ [])) ls = Reading.run-all (limits most room) (Reading.calls (limits most room) ls)
  with-limits _                         ls = refusal
  start : List (List Char) → String
  start (l ∷ ls) = with-limits (numbers 1 l) ls
  start []       = refusal
