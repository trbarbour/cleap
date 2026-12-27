{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28R, saved searches with all three limits as a compiled client, with the coin queries. A
-- line of its input is
--
--   <way> <credit> <allowance> <room> <store> <limit> <first> <query> <text> <event> ...
--
-- with all from the store on as in CA24O.Program. The ways are
--
--   b    CA28R.Session. It prints `all-output` and nothing else, not even an end of line. So the
--        length of what it prints is what `all-within` is about
--   s    the same client, for people: each reply with its two charges, then the allowance and the
--        room that are left, and the text or `no text`
--   r    pays for no page that wasn't sent (`refunding`, wrong on purpose), printed as `s`
--   k    goes on after a page that wasn't sent (`passing`, wrong on purpose), printed as `s`
--   i    CA27I's client, without an allowance, printed as `b`
--   f    CA25T's client, with a credit alone, its replies written in the same way
--
-- No proof is imported.
module CA28R.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22B.Text using (Symbol)
open import CA22M.Program using (store; only; words)
open import CA23D.Program using (events)
open import CA24O.Program using (text-line)
open import CA25T.Program using (saw)
import CA26H.Paged as P
import CA27I.Bounded as B
import CA27I.Program as BP
open import Saved.Coins
open import Saved.Funded using (Event; passed; declined)
open import Saved.Program using (letters; symbols; reason; values; wanted; query-of; none)
open import CA28R.Session
import CA28R.Frames as W
open import CA28R.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

frame : Shows (Nat × Nat) → List Symbol
frame = W.frame λ { (x , y) → x ∷ y ∷ [] }

open Sending coins frame W.notice
open Whole coins frame W.notice (W.closing coins)

reply : Reply coins → String
reply (given (shown (P.passed o)))          = saw (passed o)
reply (given (shown (P.out-of-pages vs T))) = values vs & "| " & primShowNat T & " out of pages"
reply (given (declined T C))                = saw (declined T C)
reply withheld                              = "withheld"

ending : {q : Coins} → Session coins q → String
ending s@(_ B.with-room R confirmed _ with-pages P) = primShowNat P & " and " & primShowNat R & " left\n" & by (last-text s)
  where
  by : List Symbol → String
  by [] = text-line nothing
  by s  = text-line (just s)

for-people : ({q : Coins} → Event → Session coins q → Sent q) → {q : Coins} → List Event → Session coins q → String
for-people f []           s = ending s
for-people f {q} (e ∷ es) s = by (f e s)
  where
  by : Sent q → String
  by (shut s)                = "not taken\n" & ending s
  by (o again n new m then s) = reply o & " | " & primShowNat n & " " & primShowNat m & "\n" & for-people f es s

closed-line : Closed coins → String
closed-line (refused why) = reason why
closed-line (no-room n)   = "no room for " & primShowNat n & "\n"

as-letters : List Symbol → String
as-letters s = primStringFromList (letters s)

way : Char → Maybe ((room : Nat) → {q : Coins} → List Event → Opened coins q → String)
way 'b' = just λ R es o → as-letters (all-output R es o)
way 's' = just λ { R es (closed why) → closed-line why ; R es (opened s) → for-people handle es s }
way 'r' = just λ { R es (closed why) → closed-line why ; R es (opened s) → for-people (refunding coins frame W.notice) es s }
way 'k' = just λ { R es (closed why) → closed-line why ; R es (opened s) → for-people (passing coins frame W.notice) es s }
way 'i' = just λ { R es (closed why) → closed-line why ; R es (opened (b with-pages _)) → as-letters (B.Sending.output coins BP.wire W.notice es b) }
way 'f' = just λ { R es (closed why) → closed-line why ; R es (opened ((r B.with-room _ confirmed _) with-pages _)) → as-letters (BP.free es r) }
way _   = nothing

perform : List (List Char) → String
perform ((m ∷ []) ∷ C ∷ P ∷ R ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with way m | only (number C) | only (number P) | only (number R) | store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just f | just C | just P | just R | just h | just l | just w | just q | just s | just es = f R es (open-session coins C P R l w q h s)
... | _      | _      | _      | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
