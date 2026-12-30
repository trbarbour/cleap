{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, an envelope around the text of a saved search. It is made by the application, and
-- the format inside it stays as it is:
--
--   0 . version . code of the layout . the text of Saved.Header
--
-- Saved.Header's texts begin with 1. So neither kind is ever taken for the other.
--
-- Each code is chosen so that the three numbers give 0 modulo 97 in Saved.Check. Then the whole
-- envelope still gives 1, as the text inside it does, and the same theorems about one wrong symbol
-- cover the envelope too (CA36I.EnvelopeRight). No second check number is needed.
--
-- The caller says what happens with the texts of another layout and with texts that have no
-- envelope (`Policy`). There is no default for either.
module CA36I.Envelope where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Runtime using (Tree)
open import CA22B.Text using (Symbol; code; write)
open import Saved.Opening using (Queries)
open import Saved.Print using (Print)
open import Saved.Replies
open import CA36I.Layouts

------------------------------------------------------------------------
-- The codes. Once published, a code keeps its meaning for ever (CA36I.Frozen).

envelope-version : Nat
envelope-version = 1

layout-code : Layout → Nat
layout-code (sum-first in-notation bare)  = 85
layout-code (z-first   in-notation bare)  = 183
layout-code (sum-first in-notation named) = 261
layout-code (z-first   in-notation named) = 418

layouts : List Layout
layouts = (sum-first in-notation bare) ∷ (z-first in-notation bare) ∷ (sum-first in-notation named) ∷ (z-first in-notation named) ∷ []

seal : Layout → List Symbol → List Symbol
seal l text = write (0 ∷ envelope-version ∷ layout-code l ∷ []) ++ text

-- The text to store after a reply, if there is one
seal-if : Layout → Maybe (List Symbol) → Maybe (List Symbol)
seal-if l (just text) = just (seal l text)
seal-if l nothing     = nothing

------------------------------------------------------------------------
-- What a text is

data Seen : Set where
  untagged       : Seen                               -- no envelope: a text from before
  other-version  : Seen                               -- of another version of the envelope
  unknown-layout : Seen
  sealed         : Layout → List Symbol → Seen

-- What follows this beginning, if the text has it
without : List Symbol → List Symbol → Maybe (List Symbol)
without []       cs       = just cs
without (_ ∷ _)  []       = nothing
without (p ∷ ps) (c ∷ cs) = if-same (code p == code c)
  module Without where
  if-same : Bool → Maybe (List Symbol)
  if-same true  = without ps cs
  if-same false = nothing

found : List Layout → List Symbol → Seen
found []       cs = unknown-layout
found (l ∷ ls) cs = by (without (write (layout-code l ∷ [])) cs)
  module Found where
  by : Maybe (List Symbol) → Seen
  by (just text) = sealed l text
  by nothing     = found ls cs

look : List Symbol → Seen
look cs = by (without (write (0 ∷ [])) cs)
  module Look where
  in-version : Maybe (List Symbol) → Seen
  in-version (just cs) = found layouts cs
  in-version nothing   = other-version
  by : Maybe (List Symbol) → Seen
  by (just cs) = in-version (without (write (envelope-version ∷ [])) cs)
  by nothing   = untagged

------------------------------------------------------------------------
-- What the caller wants

data Other : Set where
  refuse-other : Other
  keep-theirs  : Other                 -- go on in the layout that the text names

data Untagged : Set where
  refuse-untagged : Untagged
  taken-as        : Layout → Untagged  -- the caller answers for this. No text can confirm it.

record Policy : Set where
  field
    now         : Layout               -- of new searches
    if-other    : Other
    if-untagged : Untagged

data Unopened : Set where
  no-envelope an-other-version an-unknown-layout : Unopened
  another-layout : Layout → Unopened

data Choice : Set where
  not-opened : Unopened → Choice
  open-as    : Layout → List Symbol → Choice

same-layout : Layout → Layout → Bool
same-layout l l′ = layout-code l == layout-code l′

module _ (P : Policy) where
  open Policy P

  choose : List Symbol → Seen → Choice
  choose text untagged       = legacy if-untagged
    module Choose where
    legacy : Untagged → Choice
    legacy refuse-untagged = not-opened no-envelope
    legacy (taken-as l)    = open-as l text
  choose _    other-version  = not-opened an-other-version
  choose _    unknown-layout = not-opened an-unknown-layout
  choose _    (sealed l t)   = if-now (same-layout now l) if-other
    module Chosen where
    if-now : Bool → Other → Choice
    if-now true  _            = open-as l t
    if-now false keep-theirs  = open-as l t
    if-now false refuse-other = not-opened (another-layout l)

  ----------------------------------------------------------------------
  -- Requests. An answer comes with the layout in which it has to be written and sealed.

  data Answered (Q : Queries) : Set where
    unopened   : Unopened → Answered Q
    written-in : Layout → Reply Q → Answered Q

  opened-with : {Q : Queries} → (List Symbol → Asked Q) → Choice → Answered Q
  opened-with     f (not-opened why) = unopened why
  opened-with {Q} f (open-as l t)    = written-in l (reply Q (f t))

  answer-in : {Q : Queries} → Asked Q → Answered Q
  answer-in {Q} (begin h first q es)        = written-in now (reply Q (begin h first q es))
  answer-in     (go-on h limit w q text es) = opened-with (λ t → go-on h limit w q t es) (choose text (look text))
  answer-in     (judge limit w q text)      = opened-with (judge limit w q) (choose text (look text))

------------------------------------------------------------------------
-- Queries whose answers are rows

record Row-queries : Set₁ where
  field
    Query   : Set
    numbers : Query → List Nat
    query   : List Nat → Maybe Query
    back    : (q : Query) → query (numbers q) ≡ just q
    tree    : Query → Tree Row
    print   : Print numbers tree

queries-of : Row-queries → Queries
queries-of R = record { Query = Query ; Answer = Row ; numbers = numbers ; query = query ; back = back ; tree = tree ; print = print }
  where open Row-queries R
