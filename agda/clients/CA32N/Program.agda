{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N, EXECUTABLE SUPPORT: what the compiled comparison prints for a sequence of steps.
-- It imports Agda.Builtin.Strict through CA29M's program, so no module of the verified core may
-- import it. The first line has the shelf's three limits: `<summaries> <keys> <nodes>`. A line `!`
-- is a settling, and prints `settled <visits>` and the three numbers of the shelf. Every other
-- line is a call, as CA31N's program reads it, and prints the nodes too.
module CA32N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (_&_)
open import CA12D.Program using (lines)
open import CA13A.Stream using (Stream ; decode)
open import CA13I.Replay using (Trace)
open import CA23R.Routes using (tracing)
open import CA29M.Program using (pairs-only ; first-one ; sums ; add-up ; shown ; noted ; with-traces ; before ; refusal) renaming (summary to heights)
open import CA29M.Scoped using (Event ; only)
open import CA31N.Program using (Name ; queries ; both-trees ; named ; same-name ; place-of ; numbers)
open import CA32N.Shelf
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

------------------------------------------------------------------------
-- One sequence

module Running (m : Limits) where
  open Calls {A = Nat} same-name named tracing m public

  data Demand : Set where
    all-sums first-sums the-notes the-heights the-traces : Demand

  Told : Set
  Told = Stream (Event (Trace (Nat × Nat)))

  the-shelf : Shelf → String
  the-shelf S = " " & primShowNat (how-many S) & " " & primShowNat (all-keys S) & " " & primShowNat (all-nodes S)

  -- Nothing of the shelf is printed with the sums.
  printed : Demand → Reply → Shelf → String
  printed d r S = by d (Reply.stream r)
    where
    about-the-shelf : String
    about-the-shelf = hit (Reply.from-shelf r) & " " & primShowNat (Reply.prepared r) & the-shelf S & " | "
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

  -- One demand for each call, in their order
  all-printed : List Demand → List ((Reply ⊎ Nat) × Shelf) → String
  all-printed ds       ((inr v , S) ∷ rs) = "settled " & primShowNat v & the-shelf S & "\n" & all-printed ds rs
  all-printed (d ∷ ds) ((inl r , S) ∷ rs) = printed d r S & all-printed ds rs
  all-printed _        _                  = ""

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

module Reading (m : Limits) where
  open Running m

  read-call : Maybe Prepare → Maybe Demand → Maybe Name → Char → (n l w : Nat) → Maybe (Call × Demand)
  read-call (just y) (just d) (just x) b n l w = with-trees (both-trees x)
    where
    with-decisions : Tree Nat → Maybe Decisions → Maybe (Call × Demand)
    with-decisions t (just δ) = just (call (label x n δ) l w y t , d)
    with-decisions t nothing  = nothing
    with-trees : Maybe (Tree Nat × Tree Nat) → Maybe (Call × Demand)
    with-trees (just (t , _)) = with-decisions t (before b t)
    with-trees nothing        = nothing
  read-call _ _ _ _ _ _ _ = nothing

  line : List Char → Maybe (Call × Demand)
  line (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) = by (numbers 4 cs)
    where
    a-name : Maybe Nat → Nat → Maybe Name
    a-name (just k) p = just (k , p)
    a-name nothing  p = nothing
    by : Maybe (List Nat) → Maybe (Call × Demand)
    by (just (p ∷ n ∷ l ∷ w ∷ v ∷ [])) = read-call (preparing e v) (demand d) (a-name (place-of q queries) p) b n l w
    by _                               = nothing
  line _ = nothing

  -- All steps are read before the first one is made. An empty line says nothing.
  steps : List (List Char) → Maybe (List Step × List Demand)
  steps []                  = just ([] , [])
  steps ([] ∷ ls)           = steps ls
  steps (('!' ∷ []) ∷ ls)   = settle-first (steps ls)
    where
    settle-first : Maybe (List Step × List Demand) → Maybe (List Step × List Demand)
    settle-first (just (ps , ds)) = just (settling ∷ ps , ds)
    settle-first nothing          = nothing
  steps (l ∷ ls)            = put-first (line l) (steps ls)
    where
    put-first : Maybe (Call × Demand) → Maybe (List Step × List Demand) → Maybe (List Step × List Demand)
    put-first (just (c , d)) (just (ps , ds)) = just (a-call c ∷ ps , d ∷ ds)
    put-first _              _                = nothing

  run-all : Maybe (List Step × List Demand) → String
  run-all (just (ps , ds)) = all-printed ds (session ps [])
  run-all nothing          = refusal

program : String → String
program input = start (lines (primStringToList input))
  where
  with-limits : Maybe (List Nat) → List (List Char) → String
  with-limits (just (most ∷ keys ∷ nodes ∷ [])) ls = Reading.run-all (limits most keys nodes) (Reading.steps (limits most keys nodes) ls)
  with-limits _                                  ls = refusal
  start : List (List Char) → String
  start (l ∷ ls) = with-limits (numbers 2 l) ls
  start []       = refusal
