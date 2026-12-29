{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task><page><policy> <t> <b> <c> <fuel> <start> <at> <k> <until> <commands> <n>`, for coins of 1 and 2.
--
--   task     a  the rows of each page with its grant, each refusal, why it ends, what all pages say
--               together, and where the reader is then
--            n  the same, but only the number of pages, rows and refusals, and the sum of the realised grants
--   page     what is wrong with the page that starts at number `at`, as in CA31O.Program with its k, as long
--            as at least `until` commands are left; or c: no page has more than k rows
--   policy   d  one row first, and then twice as many each time; h  n rows, and half as many after a short
--            page; i  n + 1 rows, whatever happens; o  one row, and one more after each refusal, up to n
--
-- A line whose first word has two letters is one of CA32O.Program.
module CA33O.Program where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import Asking using (_&_)
open import CA13D.General using (size)
open import CA22M.Program using (words)
open import CA29O.Page
open import CA29O.Program using (made)
open import CA31O.Sequence using (Row ; So-far)
open import CA31O.Program using (asked ; answer ; end-shown ; all-numbers)
import CA32O.Program as Listed
open import CA33O.Adaptive
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

named : Refusal → String
named other-question = "question"
named too-long       = "long"
named wrong-row      = "row"
named wrong-next     = "next"
named wrong-status   = "status"
named too-short      = "short"
named wrong-more     = "more"

stands : So-far → String
stands s = by (standing s)
  where
  by : Standing → String
  by (rows-left cut)       = "rows left; "
  by (rows-left exhausted) = "rows left, and the search is over; "
  by none-yet              = "none yet; "
  by none-ever             = "none ever; "

ending : Taken → String
ending (_ for _ then x)   = "not an end\n"
ending (_ to _ again x)   = "not an end\n"
ending (no-more-rows s k) = "all " & primShowNat k & " " & stands s & end-shown s
ending (no-grant s k _)   = "zero " & primShowNat k & " " & stands s & end-shown s
ending (no-command s n _) = "commands " & primShowNat n & " " & stands s & end-shown s

rows-shown : List Row → String
rows-shown []             = "; "
rows-shown ((x , y) ∷ vs) = " " & primShowNat x & "," & primShowNat y & rows-shown vs

shown : Taken → String
shown (vs for n then x) = primShowNat n & ":" & rows-shown vs & shown x
shown (r to n again x)  = primShowNat n & " " & named r & "; " & shown x
shown x                 = ending x

-- Each sum is made at once, so nothing waits.
count : (pages rows refusals grants : Nat) → Taken → String
count p r f g (vs for n then x) = go (suc p) (size vs + r) (n + g)
  where
  go : Nat → Nat → Nat → String
  go zero    r       g       = ""
  go (suc p) zero    zero    = count (suc p) zero f zero x
  go (suc p) zero    (suc g) = count (suc p) zero f (suc g) x
  go (suc p) (suc r) zero    = count (suc p) (suc r) f zero x
  go (suc p) (suc r) (suc g) = count (suc p) (suc r) f (suc g) x
count p r f g (_ to _ again x)  = count p r (suc f) g x
count p r f g x                 = primShowNat p & " " & primShowNat r & " " & primShowNat f & " " & primShowNat g & " " & ending x

-- One row, and one more after each refusal, up to n
one-more : Nat → Policy
one-more n (passed _)      = 1
one-more n (refused _ m _) = if-less (n < suc m) (suc m)
  where
  if-less : Bool → Nat → Nat
  if-less true  _ = 0
  if-less false m = m

policy-of : Char → Nat → Maybe Policy
policy-of 'd' n = just doubling
policy-of 'h' n = just (halving n)
policy-of 'i' n = just (insisting n)
policy-of 'o' n = just (one-more n)
policy-of _   n = nothing

-- The first page, of length 0, is always right.
answering : Char → (t b c fuel start at k until : Nat) → Answerer
answering kind t b c fuel start at k until left (asks _ _ _ _ _ s zero) = made t b c fuel s zero
answering 'c'  t b c fuel start at k until left (asks _ _ _ _ _ s n@(suc _)) = labelled (made t b c fuel s (if-more (k < n)))
  where
  if-more : Bool → Nat
  if-more true  = k
  if-more false = n
  labelled : Page → Page
  labelled (page (asks p t b c fuel start _) vs next more end) = page (asks p t b c fuel start n) vs next more end
answering kind t b c fuel start at k until left q@(asks _ _ _ _ _ s n@(suc _)) = by (left < until)
  where
  by : Bool → Page
  by true  = answer (asked t b c fuel start at k 'g') q
  by false = answer (asked t b c fuel start at k kind) q

respond : Char → Maybe Begun → String
respond _   nothing              = "not a request\n"
respond _   (just (not-begun r)) = "at the start " & named r & "\n"
respond 'a' (just (begun x))     = shown x
respond 'n' (just (begun x))     = count 0 0 0 0 x
respond _   _                    = "not a request\n"

program : String → String
program line = by-words (words (primStringToList line))
  where
  by-words : List (List Char) → String
  by-words ((task ∷ kind ∷ policy ∷ []) ∷ ws) with all-numbers ws
  ... | just (t ∷ b ∷ c ∷ fuel ∷ start ∷ at ∷ k ∷ until ∷ commands ∷ n ∷ []) = respond task (by (policy-of policy n))
    where
    by : Maybe Policy → Maybe Begun
    by (just f) = just (from-zero f (answering kind t b c fuel start at k until) 0 t b c fuel start commands)
    by nothing  = nothing
  ... | _ = "not a request\n"
  by-words _ = Listed.program line
