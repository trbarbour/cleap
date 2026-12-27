{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28I, saved searches whose pages may be vetoed as a compiled client, with the coin
-- queries. A line of its input is
--
--   <way> <credit> <allowance> <store> <limit> <first> <query> <text> <event> ...
--
-- with all but the way and the events as in CA26H.Program. An event is one of CA23D.Program's, and
-- its pages (`p<answers>,<quota>`) are always admitted. With another letter in its place a page is
--
--   v    always vetoed
--   n    vetoed if it has no answer
--   s    vetoed if the allowance stopped it
--
-- The ways are
--
--   m    CA28I.Veto
--   b    a vetoed page is paid back, and
--   g    the search goes on after it (CA28I.Compared, wrong on purpose)
--   f    CA26H's opening, where nothing is judged, printed in the same way
--
-- For each event it prints what is said, and after strokes the transitions made again and the new ones;
-- then the text to store or `no text`. No proof is imported.
module CA28I.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (store; only; words)
open import CA23D.Limited using (Event; answered)
open import CA23D.Program using (events)
open import CA24O.Program using (text-line)
open import CA26H.Program using (saw)
import CA26H.Paged as H
open H using (Paged)
open import Saved.Coins
open import Saved.Program using (symbols; reason; wanted; query-of; none)
open import CA28I.Veto renaming (none to no-page)
open import CA28I.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Answer′ : Set
Answer′ = Nat × Nat

with-answer not-short : Admission Answer′
with-answer (H.passed (answered [] _ _)) = false
with-answer (H.out-of-pages [] _)        = false
with-answer _                            = true
not-short (H.out-of-pages _ _) = false
not-short _                    = true

judged-by : Admission Answer′ → Maybe (List Event) → Maybe (Admission Answer′ × List Event)
judged-by a (just es) = just (a , es)
judged-by a nothing   = nothing

-- One word for one event.
judge : List Char → Maybe (Admission Answer′ × List Event)
judge ('v' ∷ cs) = judged-by no-page (events (('p' ∷ cs) ∷ []))
judge ('n' ∷ cs) = judged-by with-answer (events (('p' ∷ cs) ∷ []))
judge ('s' ∷ cs) = judged-by not-short (events (('p' ∷ cs) ∷ []))
judge cs         = judged-by all (events (cs ∷ []))

asked : Admission Answer′ → List Event → Caller coins → Caller coins
asked a []       k = k
asked a (e ∷ es) k = ask e a λ _ → asked a es k

callers : List (List Char) → Maybe (Caller coins)
callers []       = just done
callers (w ∷ ws) with judge w | callers ws
... | just (a , es) | just k = just (asked a es k)
... | _             | _      = nothing

line : String → (again new : Nat) → String
line o n m = o & " | " & primShowNat n & " | " & primShowNat m & "\n"

told : Said Answer′ → String
told (passed o) = saw o
told vetoed     = "vetoed"

run-on : Way coins → {q : Coins} → Caller coins → Paged coins q → String
run-on f done            r = text-line (H.text-of coins r)
run-on f {q} (ask e a k) r = by (f a e r)
  where
  by : Handled coins q → String
  by (o again n new m then r) = line (told o) n m & run-on f (k o) r

run-free : {q : Coins} → Caller coins → Paged coins q → String
run-free done            r = text-line (H.text-of coins r)
run-free {q} (ask e a k) r = by (H.handle coins e r)
  where
  by : H.Handled coins q → String
  by (o H.replaying n adding m and r) = line (saw o) n m & run-free (k (passed o)) r

way : Char → Maybe ({q : Coins} → Caller coins → Paged coins q → String)
way 'm' = just (run-on (handle coins))
way 'b' = just (run-on (refunding coins))
way 'g' = just (run-on (going-on coins))
way 'f' = just run-free
way _   = nothing

opened-as : {q : Coins} → (Paged coins q → String) → H.Opened coins q → String
opened-as f (H.refused r) = reason r
opened-as f (H.opened r)  = f r

perform : List (List Char) → String
perform ((m ∷ []) ∷ C ∷ P ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with way m | only (number C) | only (number P) | store h | only (number l) | wanted w | query-of k t b c | symbols s | callers es
... | just f | just C | just P | just h | just l | just w | just q | just s | just es = opened-as (f es) (H.open-paged coins C P l w q h s)
... | _      | _      | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
