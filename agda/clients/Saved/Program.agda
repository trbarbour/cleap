{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, a compiled client with the coin queries. Each line of its input is one
-- request. A query is `1 t b c` or `2 t b c`. A text is written with the ten digits and a
-- point for `end`. Store and events are those of CA22M.Program.
--
--   n <store> <query> <first> <event> ...            begins a search
--   o <store> <limit> <first> <query> <text> <event> ...   opens a text
--   a <limit> <first> <query> <text>                 only the verdict on the text
--
-- `first` is a number, or in the last two a minus: then it is taken from the text. What is
-- printed is one line for each event, and then the text to store or `no text`; or the reason
-- of a refusal. No proof is imported.
module Saved.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol; end)
open import CA22M.Client using (Event; Shown; answered; there; missing; no-such-number)
open import CA22M.Program using (store; events; only; words)
open import Saved.Header using (First; as-stored; exactly; Refusal; Admitted; refused; admitted; admit)
open import Saved.Opening
open import Saved.Coins
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)
open Symbol
open Refusal

letter : Symbol → Char
letter d0 = '0'
letter d1 = '1'
letter d2 = '2'
letter d3 = '3'
letter d4 = '4'
letter d5 = '5'
letter d6 = '6'
letter d7 = '7'
letter d8 = '8'
letter d9 = '9'
letter end = '.'

symbol-of : Char → Maybe Symbol
symbol-of '0' = just d0
symbol-of '1' = just d1
symbol-of '2' = just d2
symbol-of '3' = just d3
symbol-of '4' = just d4
symbol-of '5' = just d5
symbol-of '6' = just d6
symbol-of '7' = just d7
symbol-of '8' = just d8
symbol-of '9' = just d9
symbol-of '.' = just end
symbol-of _   = nothing

letters : List Symbol → List Char
letters []       = []
letters (c ∷ cs) = letter c ∷ letters cs

symbols : List Char → Maybe (List Symbol)
symbols []       = just []
symbols (c ∷ cs) = joined (symbol-of c) (symbols cs)
  where
  joined : Maybe Symbol → Maybe (List Symbol) → Maybe (List Symbol)
  joined (just s) (just ss) = just (s ∷ ss)
  joined _        _         = nothing

reason : Refusal → String
reason too-long       = "too long\n"
reason malformed      = "malformed\n"
reason other-format   = "other format\n"
reason damaged        = "damaged\n"
reason other-counting = "other counting\n"
reason other-program  = "other program\n"
reason other-query    = "other query\n"
reason other-first    = "other first limit\n"

values : List (Nat × Nat) → String
values []             = ""
values ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & values vs

line : Shown (Nat × Nat) → String
line (answered vs T st) = values vs & "| " & primShowNat T & " " & showStatus st & "\n"
line there              = "there\n"
line (missing m)        = "missing " & primShowNat m & "\n"
line no-such-number     = "no such number\n"

text-line : {q : Coins} → Running coins q → String
text-line r = by (text-of coins r)
  where
  by : Maybe (List Symbol) → String
  by (just s) = primStringFromList (letters s) & "\n"
  by nothing  = "no text\n"

run-on : {q : Coins} → List Event → Running coins q → String
run-on []       r = text-line r
run-on {q} (e ∷ es) r = by (handle coins e r)
  where
  by : Stepped coins q → String
  by (o and r) = line o & run-on es r

opened-as : {q : Coins} → List Event → Opened coins q → String
opened-as es (refused r) = reason r
opened-as es (opened r)  = run-on es r

verdict : Admitted → String
verdict (refused r)    = reason r
verdict (admitted f T) = "admitted " & primShowNat f & " " & primShowNat T & "\n"

wanted : List Char → Maybe First
wanted ('-' ∷ []) = just as-stored
wanted cs with only (number cs)
... | just n  = just (exactly n)
... | nothing = nothing

query-of : (k t b c : List Char) → Maybe Coins
query-of k t b c with only (number k) | only (number t) | only (number b) | only (number c)
... | just k | just t | just b | just c = coins-of (k ∷ t ∷ b ∷ c ∷ [])
... | _      | _      | _      | _      = nothing

none : String
none = "not a request\n"

perform : List (List Char) → String
perform (('n' ∷ []) ∷ (h ∷ []) ∷ k ∷ t ∷ b ∷ c ∷ f ∷ es) with store h | query-of k t b c | only (number f) | events es
... | just h | just q | just f | just es = run-on es (from-the-start coins q f h)
... | _      | _      | _      | _       = none
perform (('o' ∷ []) ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just h | just l | just w | just q | just s | just es = opened-as es (open-text coins l w q h s)
... | _      | _      | _      | _      | _      | _       = none
perform (('a' ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ []) with only (number l) | wanted w | query-of k t b c | symbols s
... | just l | just w | just q | just s = verdict (admit l w (owner-of coins q) s)
... | _      | _      | _      | _      = none
perform _ = none

program : String → String
program input = each [] (primStringToList input)
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  each : List Char → List Char → String
  each so-far []          = ""
  each so-far ('\n' ∷ cs) = perform (words (back so-far [])) & each [] cs
  each so-far (c ∷ cs)    = each (c ∷ so-far) cs
