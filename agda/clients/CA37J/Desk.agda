{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37J, the owner as a program for the bundle queries. The first line has the query and the
-- first limit, and each other line is a command:
--
--   store limit calls text event ...        such as    l 90 - - p1,99
--
-- `calls` is a number, or - for as many as the owner knows to be needed. `text` is the one that the
-- user takes for the latest, or - if they don't say. Replies are written by Saved.Driver.
--
-- With the letter l on a line before all that, it is the landed client CA35I.Program, where the user
-- keeps the texts.
module CA37J.Desk where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA11J.Rounds using (Request)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event; page)
open import CA22M.Program using (words; events; store)
open import CA35I.Bundles using (Bundle; bundle; bundles)
open import CA35I.Program using (bundle-client; program)
open import CA37J.Owner
open import Saved.Driver using (Words; written; naturals; natural; symbols; none)

pages-of : List Event → Maybe (List Request)
pages-of []            = just []
pages-of (page r ∷ es) = with-front (pages-of es)
  where
  with-front : Maybe (List Request) → Maybe (List Request)
  with-front (just rs) = just (r ∷ rs)
  with-front nothing   = nothing
pages-of _             = nothing

a-command : Words → Maybe Command
a-command ((h ∷ []) ∷ limit ∷ calls ∷ text ∷ ws) = made (store h) (natural limit) (allowance-in calls) (believed-in text) (asked-in (events ws))
  where
  allowance-in : List Char → Maybe Allowance
  allowance-in ('-' ∷ []) = just as-needed
  allowance-in cs with natural cs
  ... | just n  = just (given (n ∷ []))
  ... | nothing = nothing
  believed-in : List Char → Maybe (Maybe (List Symbol))
  believed-in ('-' ∷ []) = just nothing
  believed-in cs with symbols cs
  ... | just t  = just (just t)
  ... | nothing = nothing
  asked-in : Maybe (List Event) → Maybe (List Request)
  asked-in (just es) = pages-of es
  asked-in nothing   = nothing
  made : _ → Maybe Nat → Maybe Allowance → Maybe (Maybe (List Symbol)) → Maybe (List Request) → Maybe Command
  made (just h) (just n) (just a) (just t) (just rs) = just (command h n a t rs)
  made _        _        _        _        _         = nothing
a-command _ = nothing

-- Each command is performed before the next line is read.
serve : Bundle → (first : Nat) → Held → List Char → List Char → String
turned : List Char → List Char → List Char
turned []       ds = ds
turned (c ∷ cs) ds = turned cs (c ∷ ds)

private
  said : Done bundles → String
  said (shows r _) = written bundle-client r
  said not-latest  = "not the latest text\n"

serve q first held so-far []          = ""
serve q first held so-far ('\n' ∷ cs) = by (a-command (words (turned so-far [])))
  where
  go-on-with : Done bundles → String
  go-on-with d = said d & serve q first (held-after bundles q first held d) [] cs
  by : Maybe Command → String
  by (just c) = go-on-with (perform bundles q first held c)
  by nothing  = none & serve q first held [] cs
serve q first held so-far (c ∷ cs)    = serve q first held (c ∷ so-far) cs

desk : List Char → List Char → String
desk so-far []          = none
desk so-far ('\n' ∷ cs) = by (naturals 4 (words (turned so-far [])))
  where
  by : Maybe (List Nat × Words) → String
  by (just (b ∷ t ∷ c ∷ first ∷ [] , [])) = serve (bundle b t c) first nothing-yet [] cs
  by _                                    = none
desk so-far (c ∷ cs)    = desk (c ∷ so-far) cs

with-owner : String → String
with-owner input = desk [] (primStringToList input)

either : String → String
either input = by (primStringToList input)
  where
  by : List Char → String
  by ('l' ∷ '\n' ∷ rest) = program (primStringFromList rest)
  by ('o' ∷ '\n' ∷ rest) = desk [] rest
  by _                   = "l or o is asked for\n"
