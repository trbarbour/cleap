{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26H, saved searches with a credit for replay and an allowance for new work as a compiled
-- client, with the coin queries. A line of its input is
--
--   <way> <credit> <allowance> <store> <limit> <first> <query> <text> <event> ...
--
-- with all from the store on as in CA24O.Program. The ways are
--
--   p    CA26H.Paged
--   q    the same, but a page is charged with its quota (CA26H.Compared, wrong on purpose)
--   f    CA24O's client without an allowance, printed in the same way as `p`, so that the two can
--        be timed beside each other
--
-- For each event it prints what is seen, and after strokes the transitions made again and (not
-- for `f`) the new ones; for `p` and `f` then the text to store or `no text`. No proof is imported.
module CA26H.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (store; only; words)
open import CA23D.Limited using (Event)
open import CA23D.Program using (events)
open import CA24O.Program using (said; text-line)
import CA24O.Opening as O
open import Saved.Coins
open import Saved.Program using (symbols; reason; wanted; query-of; none; values)
open import CA26H.Paged
open import CA26H.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

saw : Seen (Nat × Nat) → String
saw (passed o)          = said o
saw (out-of-pages vs T) = values vs & "| " & primShowNat T & " out of pages"

line : Seen (Nat × Nat) → (again new : Nat) → String
line o n m = saw o & " | " & primShowNat n & " | " & primShowNat m & "\n"

lines : List (Line coins) → String
lines []                   = ""
lines ((o , (n , m)) ∷ os) = line o n m & lines os

-- As `see`, and the text at the end.
run-on : {q : Coins} → List Event → Paged coins q → String
run-on []           r = text-line (text-of coins r)
run-on {q} (e ∷ es) r = by (handle coins e r)
  where
  by : Handled coins q → String
  by (o replaying n adding m and r) = line o n m & run-on es r

old-line : String → Nat → String
old-line o n = o & " | " & primShowNat n & "\n"

run-free : {q : Coins} → List Event → O.Funded coins q → String
run-free []           r = text-line (O.text-of coins r)
run-free {q} (e ∷ es) r = by (O.handle coins e r)
  where
  by : O.Stepped coins q → String
  by (o O.costing n and r) = old-line (said o) n & run-free es r

way : Char → Maybe ({q : Coins} → List Event → Paged coins q → String)
way 'p' = just run-on
way 'q' = just λ es r → lines (see-by-quota coins es r)
way 'f' = just λ { es (r with-pages _) → run-free es r }
way _   = nothing

opened-as : {q : Coins} → (Paged coins q → String) → Opened coins q → String
opened-as f (refused r) = reason r
opened-as f (opened r)  = f r

perform : List (List Char) → String
perform ((m ∷ []) ∷ C ∷ P ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with way m | only (number C) | only (number P) | store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just f | just C | just P | just h | just l | just w | just q | just s | just es = opened-as (f es) (open-paged coins C P l w q h s)
... | _      | _      | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
