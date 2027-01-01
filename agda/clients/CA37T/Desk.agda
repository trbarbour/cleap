{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37T, the owner as a program for the bundle queries, with the five releases of CA37I.Adapter.
-- The first line begins a search, or goes on with one in a new process:
--
--   b t c first               such as    1 4 1 0
--   b t c first text number   any text of this search, and the last number on the screen
--
-- Each other line is the letter of a release and a command of CA37J.Desk, such as  3 l 90 - - p1,99
--
-- With the letter l on a line before all that, it is the landed client CA35I.Program.
module CA37T.Desk where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA22B.Text using (Symbol)
open import CA22M.Program using (words)
open import CA35I.Bundles using (Bundle; bundle)
open import CA35I.Program using (program)
open import CA36I.Layouts using (Layout)
open import CA36I.Program using (client-in; bundle-app; bundle-rows; why-unopened)
open import CA36I.Envelope using (queries-of)
open import CA37I.Adapter using (old; release-2; release-3; strict-2; strict-3)
open import CA37J.Desk using (a-command)
open import CA37J.Owner using (Held; nothing-yet; holding; Command)
open import CA37T.Owner
open import Saved.Driver using (Client; Words; line; stored; reason; verdict; naturals; natural; symbols; none; whole-form)
open import Saved.Replies using (Reply; Told; refused; told; judged; ends-with; _then_)

release : List Char → Maybe Release
release ('1' ∷ []) = just the-old
release ('2' ∷ []) = just (later release-2)
release ('3' ∷ []) = just (later release-3)
release ('s' ∷ []) = just (later strict-2)
release ('t' ∷ []) = just (later strict-3)
release _          = nothing

in-layout : Layout → Client
in-layout = client-in whole-form (bundle-app release-2)

-- The lines in the layout of the rows, and then the text as it is stored
reply-in : Layout → Reply (queries-of bundle-rows) → Maybe (List Symbol) → String
reply-in l (refused why) _    = reason why
reply-in l (judged a)    _    = verdict a
reply-in l (told t)      text = all-of t
  where
  all-of : Told (queries-of bundle-rows) → String
  all-of (ends-with _) = stored (in-layout l) text
  all-of (o then t)    = line (in-layout l) o & all-of t

module _ (q : Bundle) (first : Nat) where
  said : Done bundle-rows q first old → String
  said (shows l r text _) = reply-in l r text
  said (not-opened why)   = why-unopened why
  said not-latest         = "not the latest text\n"

  turned : List Char → List Char → List Char
  turned []       ds = ds
  turned (c ∷ cs) ds = turned cs (c ∷ ds)

  -- Each command is performed before the next line is read.
  serve : Held → List Char → List Char → String
  serve was so-far []          = ""
  serve was so-far ('\n' ∷ cs) = by (words (turned so-far []))
    where
    go-on-with : Done bundle-rows q first old → String
    go-on-with d = said d & serve (held-after bundle-rows q first old was d) [] cs
    both : Maybe Release → Maybe Command → String
    both (just v) (just c) = go-on-with (perform bundle-rows q first old was v c)
    both _        _        = none & serve was [] cs
    by : Words → String
    by (v ∷ ws) = both (release v) (a-command ws)
    by []       = none & serve was [] cs
  serve was so-far (c ∷ cs)    = serve was (c ∷ so-far) cs

desk : List Char → List Char → String
desk so-far []          = none
desk so-far ('\n' ∷ cs) = by (naturals 4 (words (turned (bundle 0 0 0) 0 so-far [])))
  where
  goes-on : Bundle → Nat → Maybe Held → String
  goes-on q first (just h) = serve q first h [] cs
  goes-on q first nothing  = "not a text of this search\n"
  both : Bundle → Nat → Maybe (List Symbol) → Maybe Nat → String
  both q first (just t) (just n) = goes-on q first (restart bundle-rows q first old 90 t n)
  both _ _     _        _        = none
  by : Maybe (List Nat × Words) → String
  by (just (b ∷ t ∷ c ∷ first ∷ [] , []))          = serve (bundle b t c) first nothing-yet [] cs
  by (just (b ∷ t ∷ c ∷ first ∷ [] , s ∷ n ∷ [])) = both (bundle b t c) first (symbols s) (natural n)
  by _                                             = none
desk so-far (c ∷ cs)    = desk (c ∷ so-far) cs

either : String → String
either input = by (primStringToList input)
  where
  by : List Char → String
  by ('l' ∷ '\n' ∷ rest) = program (primStringFromList rest)
  by ('o' ∷ '\n' ∷ rest) = desk [] rest
  by _                   = "l or o is asked for\n"
