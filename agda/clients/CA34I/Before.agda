{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, the reference for the coins: what Saved.Program was before it became a client of
-- Saved.Driver, as it was written there. CA34I.Same proves that the driver replies the same, and
-- ca34i/run.py compares the compiled programs. Letters, the words for refusals and `query-of`
-- were moved or kept, not changed, so they are imported.
module CA34I.Before where

open import Kics.Base
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event; Shown; answered; there; missing; no-such-number)
open import CA22M.Program using (store; events; only; words)
open import Saved.Header using (admit)
open import Saved.Opening
open import Saved.Coins
open import Saved.Program using (letters; symbols; reason; verdict; wanted; none; query-of)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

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
