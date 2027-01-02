{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38J, a reader for what CA37T.Desk displayed, in one fixed layout. It takes characters.
--
--   page line        0,1 2,0 | 40 exhausted
--   other lines      there / missing 3 / no such number
--   a text           1.1.4194...
--   a remark         why nothing was done
--
-- `printed` says how each is written. `read-line` takes a complete line, and only if it is written in
-- exactly that way: it prints what it found again, and compares. `read-all` takes any characters:
-- the complete lines, and what follows the last end of a line. CA38J.LinesRight has the proofs, and
-- CA38J.Printed compares `printed` with the program that displays.
module CA38J.Lines where

open import Kics.Base
open import Kics.Runtime using (Status; exhausted; cut)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String using (primStringToList)
open import CA22B.Text using (Symbol; read)
open import CA22M.Client using (Shown; answered; there; missing; no-such-number)
open import CA36I.Envelope using (Unopened; no-envelope; an-other-version; an-unknown-layout; another-layout)
open import CA36I.Layouts hiding (x; y; z)
open import Saved.Header using (Refusal)
open Symbol
open Refusal

------------------------------------------------------------------------
-- What one line can say

data Remark : Set where
  no-text             : Remark                     -- at the end of a reply, in place of a text
  refused             : Refusal → Remark
  not-opened          : Unopened → Remark
  not-latest          : Remark
  not-of-this-search  : Remark
  not-a-request       : Remark

data Said : Set where
  line   : Shown Row → Said
  text   : List Symbol → Said
  remark : Remark → Said

------------------------------------------------------------------------
-- How it is written, without the end of the line

decimal : Nat → List Char
decimal n = letters (numeral n)

status-word : Status → List Char
status-word exhausted = primStringToList "exhausted"
status-word cut       = primStringToList "cut"

refusal-words : Refusal → List Char
refusal-words too-long       = primStringToList "too long"
refusal-words malformed      = primStringToList "malformed"
refusal-words other-format   = primStringToList "other format"
refusal-words damaged        = primStringToList "damaged"
refusal-words other-counting = primStringToList "other counting"
refusal-words other-program  = primStringToList "other program"
refusal-words other-query    = primStringToList "other query"
refusal-words other-first    = primStringToList "other first limit"

layout-words : Layout → List Char
layout-words (sum-first in-notation bare)  = primStringToList "other layout: sum first"
layout-words (z-first   in-notation bare)  = primStringToList "other layout: z first"
layout-words (sum-first in-notation named) = primStringToList "other layout: sum first, with names"
layout-words (z-first   in-notation named) = primStringToList "other layout: z first, with names"

words-of : Remark → List Char
words-of no-text                        = primStringToList "no text"
words-of (refused why)                  = refusal-words why
words-of (not-opened no-envelope)        = primStringToList "no layout is stored with this text"
words-of (not-opened an-other-version)   = primStringToList "other envelope"
words-of (not-opened an-unknown-layout)  = primStringToList "unknown layout"
words-of (not-opened (another-layout l)) = layout-words l
words-of not-latest                     = primStringToList "not the latest text"
words-of not-of-this-search             = primStringToList "not a text of this search"
words-of not-a-request                  = primStringToList "not a request"

line-as : Layout → Shown Row → List Char
line-as l (answered vs n w) = letters (shown l vs) ++ '|' ∷ ' ' ∷ (decimal n ++ ' ' ∷ status-word w)
line-as l there             = primStringToList "there"
line-as l (missing n)       = primStringToList "missing " ++ decimal n
line-as l no-such-number    = primStringToList "no such number"

printed : Layout → Said → List Char
printed l (line o)   = line-as l o
printed l (text t)   = letters (digits-as t)
printed l (remark r) = words-of r

printed-all : Layout → List Said → List Char
printed-all l []       = []
printed-all l (s ∷ ss) = printed l s ++ '\n' ∷ printed-all l ss

------------------------------------------------------------------------
-- Reading one complete line. First a guess, which the comparison at the end confirms.

same-chars : List Char → List Char → Bool
same-chars []       []       = true
same-chars []       (_ ∷ _)  = false
same-chars (_ ∷ _)  []       = false
same-chars (c ∷ cs) (d ∷ ds) = (primCharToNat c == primCharToNat d) && same-chars cs ds

only-if-so : Bool → Said → Maybe Said
only-if-so true  s = just s
only-if-so false _ = nothing

Split : Set
Split = Maybe (List Char × List Char)

-- What is before the first bar or space, and what is after it
with-front : Char → Split → Split
with-front c (just (before , after)) = just (c ∷ before , after)
with-front c nothing                 = nothing

at-bar at-space : List Char → Split
at-bar []         = nothing
at-bar ('|' ∷ cs) = just ([] , cs)
at-bar (c ∷ cs)   = with-front c (at-bar cs)
at-space []         = nothing
at-space (' ' ∷ cs) = just ([] , cs)
at-space (c ∷ cs)   = with-front c (at-space cs)

one-of : List Nat → Maybe Nat
one-of (n ∷ []) = just n
one-of _        = nothing

number-from : List Char → Maybe Nat
number-from cs = by (signs cs)
  module Number-from where
  by : Maybe (List Sign) → Maybe Nat
  by (just ss) = one-of (read (numbers-in ss ++ end ∷ []))
  by nothing   = nothing

status-from : List Char → Maybe Status
status-from ('c' ∷ _) = just cut
status-from ('e' ∷ _) = just exhausted
status-from _         = nothing

page-of : Maybe (List Row) → Maybe Nat → Maybe Status → Maybe Said
page-of (just vs) (just n) (just w) = just (line (answered vs n w))
page-of _         _        _        = nothing

-- After the bar: a space, the number, a space and the status
ended : Maybe (List Row) → Split → Maybe Said
ended vs (just ([] , cs)) = by (at-space cs)
  module Ended where
  by : Split → Maybe Said
  by (just (n , w)) = page-of vs (number-from n) (status-from w)
  by nothing        = nothing
ended vs _                = nothing

only-digits : List Sign → Maybe (List Symbol)
only-digits []             = just []
only-digits (digit c ∷ ss) = by (only-digits ss)
  module Only-digits where
  by : Maybe (List Symbol) → Maybe (List Symbol)
  by (just cs) = just (c ∷ cs)
  by nothing   = nothing
only-digits _              = nothing

missing-as : Maybe Nat → Maybe Said
missing-as (just n) = just (line (missing n))
missing-as nothing  = nothing

others : List Said
others = line there ∷ line no-such-number ∷ remark no-text
       ∷ remark (refused too-long) ∷ remark (refused malformed) ∷ remark (refused other-format) ∷ remark (refused damaged)
       ∷ remark (refused other-counting) ∷ remark (refused other-program) ∷ remark (refused other-query) ∷ remark (refused other-first)
       ∷ remark (not-opened no-envelope) ∷ remark (not-opened an-other-version) ∷ remark (not-opened an-unknown-layout)
       ∷ remark (not-opened (another-layout (sum-first in-notation bare)))  ∷ remark (not-opened (another-layout (z-first in-notation bare)))
       ∷ remark (not-opened (another-layout (sum-first in-notation named))) ∷ remark (not-opened (another-layout (z-first in-notation named)))
       ∷ remark not-latest ∷ remark not-of-this-search ∷ remark not-a-request ∷ []

module _ (l : Layout) where

  first-that : List Said → List Char → Maybe Said
  first-that []       cs = nothing
  first-that (s ∷ ss) cs = by (same-chars (printed l s) cs)
    module First-that where
    by : Bool → Maybe Said
    by true  = just s
    by false = first-that ss cs

  in-words : List Char → Maybe Said
  in-words ('m' ∷ 'i' ∷ 's' ∷ 's' ∷ 'i' ∷ 'n' ∷ 'g' ∷ ' ' ∷ cs) = missing-as (number-from cs)
  in-words cs                                                   = first-that others cs

  without-bar : List Char → Maybe Said
  without-bar cs = by (signs cs)
    module Without-bar where
    as-text : Maybe (List Symbol) → Maybe Said
    as-text (just t) = just (text t)
    as-text nothing  = nothing
    by : Maybe (List Sign) → Maybe Said
    by (just ss) = as-text (only-digits ss)
    by nothing   = in-words cs

  guess : List Char → Maybe Said
  guess cs = by (at-bar cs)
    module Guess where
    by : Split → Maybe Said
    by (just (front , after)) = ended (rows-from l front) (at-space after)
    by nothing                = without-bar cs

  confirmed : List Char → Maybe Said → Maybe Said
  confirmed cs (just s) = only-if-so (same-chars (printed l s) cs) s
  confirmed cs nothing  = nothing

  read-line : List Char → Maybe Said
  read-line cs = confirmed cs (guess cs)

------------------------------------------------------------------------
-- All characters: the lines that ended, and the rest

Lines : Set
Lines = List (List Char) × List Char

is-end : Char → Bool
is-end c = primCharToNat c == 10

add-char : Bool → Char → Lines → Lines
add-char true  c (ws , rest)     = [] ∷ ws , rest
add-char false c ([] , rest)     = [] , c ∷ rest
add-char false c (w ∷ ws , rest) = (c ∷ w) ∷ ws , rest

in-lines : List Char → Lines
in-lines []       = [] , []
in-lines (c ∷ cs) = add-char (is-end c) c (in-lines cs)

-- What was read is kept, whatever follows it.
data After : Set where
  unfinished : List Char → After            -- a last line without its end, or nothing
  malformed  : List Char → After            -- a complete line that no program of CA37T writes

record Found : Set where
  constructor found
  field
    said  : List Said
    after : After

module _ (l : Layout) where

  cons : Said → Found → Found
  cons s (found ss a) = found (s ∷ ss) a

  read-lines : List (List Char) → List Char → Found
  read-lines []       rest = found [] (unfinished rest)
  read-lines (w ∷ ws) rest = by (read-line l w)
    module Read-lines where
    by : Maybe Said → Found
    by (just s) = cons s (read-lines ws rest)
    by nothing  = found [] (malformed w)

  read-all : List Char → Found
  read-all cs = read-lines (fst (in-lines cs)) (snd (in-lines cs))

-- The lines about the search: what CA38I and CA37T call the lines on the screen
on-the-screen : List Said → List (Shown Row)
on-the-screen []              = []
on-the-screen (line o ∷ ss)   = o ∷ on-the-screen ss
on-the-screen (text _ ∷ ss)   = on-the-screen ss
on-the-screen (remark _ ∷ ss) = on-the-screen ss
