{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25I, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <input> <command> <command> ...
--
-- with the ways `b`, one balance for all openings, and `c`, the credit anew for each opening
-- (CA25I.Compared, wrong on purpose), and the commands
--
--   o <store> <limit> <first> <query> <text>    opens a text, all written as for Saved.Program
--   t <place> <event>                           an event of CA23D.Program (`w`, `p`, `l`, `c`)
--   s <place>                                   the text to store
--   x <place>                                   closes
--
-- It prints a line for each command: what is seen, and after strokes the transitions and the
-- symbols charged. No proof is imported.
module CA25I.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA22M.Program using (store; only; words)
open import CA23D.Limited using (Event; Shown; answered; there; suspended; out-of-credit; no-such-number)
open import CA23D.Program using (events)
open import Saved.Coins
open import Saved.Program using (letters; symbols; values; wanted; query-of; none)
open import Saved.Header using (Refusal; malformed; other-format; damaged; other-counting; other-program; other-query; other-first)
open import CA25I.Desk hiding (too-long)
open import CA25I.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

said : Shown (Nat × Nat) → String
said (answered vs T st) = values vs & "| " & primShowNat T & " " & showStatus st
said there              = "there"
said (suspended m)      = "suspended " & primShowNat m
said (out-of-credit m)  = "out of credit " & primShowNat m
said no-such-number     = "no such number"

why : Refusal → String
why Refusal.too-long = "too long"
why malformed        = "malformed"
why other-format     = "other format"
why damaged          = "damaged"
why other-counting   = "other counting"
why other-program    = "other program"
why other-query      = "other query"
why other-first      = "other first limit"

saw : Seen coins → String
saw (refused r)  = why r
saw out-of-input = "out of input"
saw (opened n T) = "opened " & primShowNat n & " " & primShowNat T
saw (told o)     = said o
saw (its-text s) = primStringFromList (letters s)
saw no-text      = "no text"
saw closed       = "closed"
saw nobody       = "nobody"

lines : List (Line coins) → String
lines []                   = ""
lines ((o , (n , m)) ∷ os) = saw o & " | " & primShowNat n & " | " & primShowNat m & "\n" & lines os

also : Maybe (Command coins) → Maybe (List (Command coins)) → Maybe (List (Command coins))
also (just c) (just cs) = just (c ∷ cs)
also _        _         = nothing

opening : (h l w k t b c s : List Char) → Maybe (Command coins)
opening (h ∷ []) l w k t b c s with store h | only (number l) | wanted w | query-of k t b c | symbols s
... | just h | just l | just w | just q | just s = just (open-text l w q h s)
... | _      | _      | _      | _      | _      = nothing
opening _ l w k t b c s = nothing

telling : (n e : List Char) → Maybe (Command coins)
telling n e with only (number n) | events (e ∷ [])
... | just n | just (e ∷ []) = just (tell n e)
... | _      | _             = nothing

at-place : (Nat → Command coins) → List Char → Maybe (Command coins)
at-place f n with only (number n)
... | just n  = just (f n)
... | nothing = nothing

commands : List (List Char) → Maybe (List (Command coins))
commands []                                                             = just []
commands (('o' ∷ []) ∷ h ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ ws) = also (opening h l w k t b c s) (commands ws)
commands (('t' ∷ []) ∷ n ∷ e ∷ ws)                                 = also (telling n e) (commands ws)
commands (('s' ∷ []) ∷ n ∷ ws)                                      = also (at-place text-of n) (commands ws)
commands (('x' ∷ []) ∷ n ∷ ws)                                      = also (at-place close n) (commands ws)
commands _                                                              = nothing

way : Char → Maybe ((C I : Nat) → Caller coins → List (Line coins))
way 'b' = just λ C I k → serve coins k (opening-desk coins C I)
way 'c' = just λ C I k → serve-anew coins C k (opening-desk coins C I)
way _   = nothing

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ I ∷ ws) with way w | only (number C) | only (number I) | commands ws
... | just f | just C | just I | just cs = lines (f C I (says coins cs))
... | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
