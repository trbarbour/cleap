{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24O, saved searches with a credit as a compiled client, with the coin queries. The
-- input is that of Saved.Program, and a query, a text and the first limit are written as
-- there. Events are those of CA23D.Program (`w`, `p`, `l` and `c`).
--
--   o <credit> <store> <limit> <first> <query> <text> <event> ...   opens a text with that credit
--   r <credit> <store> <limit> <first> <query> <text> <event> ...   the same, but a move gives
--                          the credit back. Wrong on purpose
--   n <store> <query> <first>       the text of the very beginning
--
-- What is printed is one line for each event, what is shown and after a stroke the
-- transitions charged, and then the text to store or `no text`; or the reason of a refusal. No proof
-- is imported.
module CA24O.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA22M.Program using (store; only; words)
open import CA23D.Limited using (Event; move-to; Shown; answered; there; suspended; out-of-credit; no-such-number; client)
open import CA23D.Program using (events)
open import Saved.Coins
open import Saved.Opening as S using (from-the-start)
open import Saved.Program using (letters; symbols; reason; values; wanted; query-of; none)
open import CA22B.Text using (Symbol)
open import CA24O.Opening
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

said : Shown (Nat × Nat) → String
said (answered vs T st) = values vs & "| " & primShowNat T & " " & showStatus st
said there              = "there"
said (suspended m)      = "suspended " & primShowNat m
said (out-of-credit m)  = "out of credit " & primShowNat m
said no-such-number     = "no such number"

text-line : Maybe (List Symbol) → String
text-line (just s) = primStringFromList (letters s) & "\n"
text-line nothing  = "no text\n"

-- What to do with the credit before an event.
same-credit : {q : Coins} → Event → Funded coins q → Funded coins q
same-credit e r = r

given-back : Nat → {q : Coins} → Event → Funded coins q → Funded coins q
given-back C (move-to _) (client T _ z from-first first) = client T C z from-first first
given-back C _           r                               = r

run-on : {q : Coins} → (Event → Funded coins q → Funded coins q) → List Event → Funded coins q → String
run-on f []           r = text-line (text-of coins r)
run-on {q} f (e ∷ es) r = by (handle coins e (f e r))
  where
  by : Stepped coins q → String
  by (o costing n and r) = said o & " | " & primShowNat n & "\n" & run-on f es r

opened-as : {q : Coins} → (Event → Funded coins q → Funded coins q) → List Event → Opened coins q → String
opened-as f es (refused r) = reason r
opened-as f es (opened r)  = run-on f es r

open-with : (Nat → {q : Coins} → Event → Funded coins q → Funded coins q) → List (List Char) → String
open-with f (C ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with only (number C) | store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just C | just h | just l | just w | just q | just s | just es = opened-as (f C) es (open-funded coins C l w q h s)
... | _      | _      | _      | _      | _      | _      | _       = none
open-with f _ = none

perform : List (List Char) → String
perform (('o' ∷ []) ∷ ws) = open-with (λ _ → same-credit) ws
perform (('r' ∷ []) ∷ ws) = open-with given-back ws
perform (('n' ∷ []) ∷ (h ∷ []) ∷ k ∷ t ∷ b ∷ c ∷ f ∷ []) with store h | query-of k t b c | only (number f)
... | just h | just q | just f = text-line (S.text-of coins (from-the-start coins q f h))
... | _      | _      | _      = none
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
