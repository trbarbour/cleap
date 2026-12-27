{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27I, saved searches with bounded output as a compiled client, with the coin queries. A line
-- of its input is
--
--   <way> <credit> <room> <store> <limit> <first> <query> <text> <event> ...
--
-- with all from the store on as in CA24O.Program. The ways are
--
--   b    CA27I.Bounded. What it prints is `output` and nothing else, not even an end of line.
--        So the length of what it prints is what the theorems are about
--   s    the same client, for people: what is replied to each event and the transitions charged,
--        then the room that is left, and the text or `no text`
--   k    goes on after a page that wasn't sent (`skipping`, wrong on purpose), printed as `b`
--   u    doesn't keep room for the text (`greedy`, wrong on purpose), printed as `b`
--   f    CA25T's client, without a bound, with its replies written in the same way
--
-- If the text isn't opened, a line says why, whatever the room. No proof is imported.
module CA27I.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22B.Text using (Symbol)
open import CA22M.Program using (store; only; words)
open import CA23D.Limited using (Event)
open import CA23D.Program using (events)
open import CA24A.Declining using (Seen)
open import CA24O.Opening using (Funded; text-of)
open import CA24O.Program using (text-line)
open import CA25T.Opening as T using (Handled; _charging_and_)
open import CA25T.Program using (saw)
open import Saved.Coins
open import Saved.Program using (letters; symbols; reason; wanted; query-of; none)
open import CA27I.Bounded
open import CA27I.Compared
import CA27I.Wire as W
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

wire : Seen (Nat × Nat) → List Symbol
wire = W.wire λ { (x , y) → x ∷ y ∷ [] }

open Sending coins wire W.notice

line : Reply coins → Nat → String
line (given o) n = saw o & " | " & primShowNat n & "\n"
line withheld  n = "withheld | " & primShowNat n & "\n"

for-people : {q : Coins} → List Event → Bounded coins q → String
for-people [] b@(_ with-room R confirmed _) = primShowNat R & " left\n" & by (last-text b)
  where
  by : List Symbol → String
  by [] = text-line nothing
  by s  = text-line (just s)
for-people {q} (e ∷ es) b = by (handle e b)
  where
  by : Sent q → String
  by (shut b)              = "not taken\n" & for-people [] b
  by (o charging n and b′) = line o n & for-people es b′

-- CA25T's client. The text at the end is only there if the search is ready.
free : {q : Coins} → List Event → Funded coins q → List Symbol
free [] r = by (text-of coins r)
  where
  by : Maybe (List Symbol) → List Symbol
  by (just s) = s
  by nothing  = []
free {q} (e ∷ es) r = by (T.handle coins e r)
  where
  by : Handled coins q → List Symbol
  by (o charging _ and r) = wire o ++ free es r

as-letters : List Symbol → String
as-letters s = primStringFromList (letters s)

way : Char → Maybe ({q : Coins} → List Event → Bounded coins q → String)
way 'b' = just λ es b → as-letters (output es b)
way 's' = just for-people
way 'k' = just λ es b → as-letters (skipping coins wire W.notice es b)
way 'u' = just λ es b → as-letters (greedy coins wire W.notice es b)
way 'f' = just λ { es (r with-room _ confirmed _) → as-letters (free es r) }
way _   = nothing

opened-as : {q : Coins} → (Bounded coins q → String) → Opened coins q → String
opened-as f (refused r) = reason r
opened-as f (no-room n) = "no room for " & primShowNat n & "\n"
opened-as f (opened b)  = f b

perform : List (List Char) → String
perform ((m ∷ []) ∷ C ∷ R ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with way m | only (number C) | only (number R) | store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just f | just C | just R | just h | just l | just w | just q | just s | just es = opened-as (f es) (open-bounded coins C R l w q h s)
... | _      | _      | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
