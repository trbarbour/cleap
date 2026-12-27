{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25T, saved searches with a credit and guarded moves as a compiled client, with the
-- coin queries. A line of its input is
--
--   <way> <credit> <store> <limit> <first> <query> <text> <event> ...
--
-- with all but the way as in CA24O.Program. The ways are
--
--   g    CA25T.Opening, by the rule while-able
--   f    CA24O.Opening, without a guard
--   s    compares with the number in the text (CA25T.Compared, wrong on purpose)
--
-- For each event it prints what is seen, and after a stroke the transitions charged; for `g`
-- and `f` then the text to store or `no text`. No proof is imported.
module CA25T.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (store; only; words)
open import CA23D.Limited using (Event; client)
open import CA23D.Program using (events)
open import CA24A.Declining using (Seen; passed; declined)
open import CA24O.Opening using (Funded; _from-first_; Stepped; _costing_and_; Opened; refused; opened; open-funded; text-of) renaming (handle to unguarded)
open import CA24O.Program using (said; text-line)
open import Saved.Coins
open import Saved.Program using (symbols; reason; wanted; query-of; none)
open import CA25T.Opening
open import CA25T.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

saw : Seen (Nat × Nat) → String
saw (passed o)     = said o
saw (declined T C) = "declined " & primShowNat T & " " & primShowNat C

line : Seen (Nat × Nat) → Nat → String
line o n = saw o & " | " & primShowNat n & "\n"

lines : List (Seen (Nat × Nat) × Nat) → String
lines []             = ""
lines ((o , n) ∷ os) = line o n & lines os

-- As `see`, and the text at the end.
guarded-on : {q : Coins} → List Event → Funded coins q → String
guarded-on []           r = text-line (text-of coins r)
guarded-on {q} (e ∷ es) r = by (handle coins e r)
  where
  by : Handled coins q → String
  by (o charging n and r) = line o n & guarded-on es r

unguarded-on : {q : Coins} → List Event → Funded coins q → String
unguarded-on []           r = text-line (text-of coins r)
unguarded-on {q} (e ∷ es) r = by (unguarded coins e r)
  where
  by : Stepped coins q → String
  by (o costing n and r) = line (passed o) n & unguarded-on es r

stale-on : {q : Coins} → List Event → Funded coins q → String
stale-on es r@(client T _ _ from-first _) = lines (see-stale coins T es r)

way : Char → Maybe ({q : Coins} → List Event → Funded coins q → String)
way 'g' = just guarded-on
way 'f' = just unguarded-on
way 's' = just stale-on
way _   = nothing

opened-as : {q : Coins} → (Funded coins q → String) → Opened coins q → String
opened-as f (refused r) = reason r
opened-as f (opened r)  = f r

perform : List (List Char) → String
perform ((m ∷ []) ∷ C ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with way m | only (number C) | store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just f | just C | just h | just l | just w | just q | just s | just es = opened-as (f es) (open-funded coins C l w q h s)
... | _      | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
