{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. The requests are CA32Q's: a question, a way, perhaps decisions, a slash, perhaps the decisions of a path, and
-- the numbers t, b, c, the solver's budget, the fuel, the probes and the credit. The ways of this step keep the number t:
--   Q   CA32Q's client             q   as it was
--   S   settled at once (CA23Q)    w   as it was
--   N   the installed client       c   as it was
-- And the parts, each up to its result, to tell where the number is walked through:
--   H   the target as a number of the source language, only its first constructor
--   E   the same number to its end
--   O   the route of CA19F         P   this step's route: h for hints, p for none
--   L   behind this step's route: how many keys the sum has
--   G   behind it: the hunt through the guard alone, as CA32Q's m
--   R   behind it: the solver's report, how many answers it has
--   K   behind it: how many keys all draws have, which the installed client gathers
--   the others as in CA32Q.Program
module CA34P.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import Kics.Types using (Natᴸ ; zeroᴸ ; sucᴸ)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers ; lines)
open import CA19F.Package using (Route ; hints-for ; plain ; route)
open import CA19F.Program using (numeral?)
open import CA20F.Use using (the-sum's)
open import CA22O.Search using (Made ; made)
open import CA22O.Use using (sum-keys ; draw-keys ; made-on)
open import CA23Q.Use using (whole-one)
open import CA24P.Package using (both-indexes)
open import CA28O.Preset using (route-after)
open import CA29Q.Program using (decide-by ; bad)
open import CA30C.Path using (bits ; follow)
open import CA30Q.Desk using (Posed ; Question)
open import CA30Q.Program using (settled-text ; question)
import CA31C.Program as Requests
open Requests using (Wanted ; wanted ; keys-of)
open import CA32C.Indexed using (Says ; path ; none ; stopped)
open import CA32Q.Join using (start)
open import CA32Q.Metered using (hunt)
import CA32Q.Program as Before
open import CA34P.Questions
open import CA34P.Target
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

given-by : Char → Nat → Nat → Nat → Maybe Given
given-by 'p' t b c = just (both-after t b c)
given-by 'o' t b c = just (one-after t b c)
given-by 'n' t b c = just (two-hidden t b c)
given-by q   t b c = by (question q t b c)
  where
  by : Maybe Question → Maybe Given
  by (just q) = just (on-desk q)
  by nothing  = nothing

size-of : {A : Set} → List A → Nat
size-of []       = 0
size-of (_ ∷ xs) = suc (size-of xs)

number : Nat → String
number n = primShowNat n & "\n"

kind : Route → String
kind (hints-for _ _) = "h\n"
kind plain           = "p\n"

respond : (t : Nat) → Char → Given → (k m n c : Nat) → (δ ρ : Decisions) → String
respond t w G@(given Q x) k m n c δ ρ = by w
  where
  open Posed Q
  kept : Route
  kept = route-after δ (route-with offer [] args x)
  said : Says × Nat → String
  said (path _ l , d) = "p " & primShowNat (n - l) & " " & number d
  said (none l   , d) = "n " & primShowNat (n - l) & " " & number d
  said (stopped  , d) = "s " & number d
  keys-count all-count hunted reported : Route → String
  keys-count (hints-for t P) = number (size-of (sum-keys true P))
  keys-count plain           = kind plain
  all-count  (hints-for t P) = number (size-of (draw-keys true P))
  all-count  plain           = kind plain
  hunted     (hints-for t P) = said (hunt (follow (bits ρ)) n (start t P (sum-keys true P)) c)
  hunted     plain           = kind plain
  reported   (hints-for t P) = with-keys (sum-keys true P)
    where
    with-keys : List ID → String
    with-keys ks = count (made-on k m true ks t P)
      where
      count : Made _ (Nat × Nat) → String
      count (made xs _ _) = number (size-of xs)
  reported   plain           = kind plain
  first : Natᴸ → String
  first zeroᴸ    = "zero\n"
  first (sucᴸ _) = "more\n"
  first _        = bad
  all : Maybe Nat → String
  all (just n) = number n
  all nothing  = bad
  by : Char → String
  by 'Q' = settled-text (reply G k m n c (follow (bits ρ)) δ)
  by 'S' = settled-text (ask-one-with k m offer [] args x)
  by 'w' = settled-text (whole-one k m both-indexes the-sum's (route offer [] args) its-tree)
  by 'N' = settled-text (ask-installed-with k m offer [] args x)
  by 'H' = first (numᴸ t)
  by 'E' = all (numeral? (numᴸ t))
  by 'O' = kind (route offer [] args)
  by 'P' = kind kept
  by 'L' = keys-count kept
  by 'G' = hunted kept
  by 'R' = reported kept
  by 'K' = all-count kept
  by w   = Before.respond w (wanted Q k m n c δ ρ)

------------------------------------------------------------------------
-- Reading, as in CA32Q.Program

-- What is printed for a question and a way with these digits. The numbers arrive with the last one first.
answered : Char → Char → List Char → List Char → Maybe (List Nat) → String
answered q w ds ps (just (r ∷ n ∷ m ∷ k ∷ c ∷ b ∷ t ∷ [])) = with-question (given-by q t b c)
  where
  with-question : Maybe Given → String
  with-question nothing  = bad
  with-question (just G) = by-digits ds ps
    where
    decided-as : Maybe Decisions → Maybe Decisions → String
    decided-as (just δ) (just ρ) = respond t w G k m n r δ ρ
    decided-as _        _        = bad
    -- Without digits nobody needs the keys.
    by-digits : List Char → List Char → String
    by-digits [] [] = respond t w G k m n r [] []
    by-digits ds ps = on (keys-of (Given.asked G))
      where
      on : List ID → String
      on ks = decided-as (decide-by ds ks) (decide-by ps ks)
answered _ _ _ _ _ = bad

request : List Char → String
request (q ∷ w ∷ cs) = decisions cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  with-path : List Char → List Char → List Char → String
  with-path []         ds ps = bad
  with-path (' ' ∷ cs) ds ps = answered q w ds (back ps []) (numbers 7 (' ' ∷ cs) [])
  with-path (c ∷ cs)   ds ps = with-path cs ds (c ∷ ps)
  decisions : List Char → List Char → String
  decisions []         ds = bad
  decisions ('/' ∷ cs) ds = with-path cs (back ds []) []
  decisions (c ∷ cs)   ds = decisions cs (c ∷ ds)
request _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
