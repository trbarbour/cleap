{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    a ticket for the first question with j units, and then k more for the second question from
--        that ticket: the reply, or "another question"
--   o    one demand of j + k units for the second question
--   e    a ticket for the second question without a unit, and then j + k times one more
--   u    the same with CA29J's continuation, which has no ticket and no code
--   b    CA28F with all j + k units for the second question, and the verdict afterwards
--   w    wrong on purpose: the first question's reply goes on as the second question
--   v    the same, but only if both questions stand at the same bounds after j units
-- A reply is: yes, no or the two bounds; the units left, the status, the blocks that were counted and
-- the splits still closed. The numbers: j, k, how many numbers the first code has, that code, and the
-- second one. A code: 0 for leftmost or 1 for widest first, the target, and those of CA23F's program.
module CA30J.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Interval using (Bounds ; _to_)
open import CA23F.Program using (Request ; request ; whole ; numbers ; one ; status-shown ; _>>=_)
open import CA28F.Inspect
open import CA29J.Ask
open import CA29J.Program using (verdict-shown ; judged)
open import CA30J.Exact using (module Safe)
open import CA30J.Tied
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

means : Code → Maybe (Question Nat)
means (0 ∷ t ∷ ns) = whole ns >>= λ (request f m ws δ p) → just (question m ws leftmost t f δ p)
means (1 ∷ t ∷ ns) = whole ns >>= λ (request f m ws δ p) → just (question m ws widest t f δ p)
means _            = nothing

open Desk means
open Safe means using (then-more)

reply-shown : Question Nat → Reply Nat → String
reply-shown q r = verdict-shown (says r) & " " & primShowNat (credit r) & " " & status-shown (says-of q) & " " & primShowNat (solves (state r)) & " " & primShowNat (size (widths (state r))) & "\n"

ticket-shown : Maybe Ticket → String
ticket-shown (just T) = reply-shown (about T) (reply-of T)
ticket-shown nothing  = "another question\n"

one-by-one : Nat → Code → Ticket → Maybe Ticket
one-by-one zero    c T = just T
one-by-one (suc k) c T = resume c 1 T >>= one-by-one k c

untied : Nat → Question Nat → Reply Nat → Reply Nat
untied zero    q r = r
untied (suc k) q r = untied k q (onward q 1 r)

same-bounds : Bounds → Bounds → Bool
same-bounds (a to b) (c to d) = both (a == c) (b == d)
  where
  both : Bool → Bool → Bool
  both true  t = t
  both false _ = false

if-same : Bool → String → String
if-same true  s = s
if-same false _ = "another question\n"

served : Char → Nat → Nat → Code → Code → Question Nat → Question Nat → String
served 'p' j k c d q r = ticket-shown (then-more d k (issue c j))
served 'o' j k c d q r = ticket-shown (issue d (j + k))
served 'e' j k c d q r = ticket-shown (issue d 0 >>= one-by-one (j + k) d)
served 'u' j k c d q r = reply-shown r (untied (j + k) r (demand r 0))
served 'b' j k c d q r = reply-shown r (judged (target r) (looked (width r) (keys r) (order r) (j + k) (pieces (width r) (keys r) (fuel r) (given r) (plan r))))
served 'w' j k c d q r = reply-shown r (onward r k (demand q j))
served 'v' j k c d q r = if-same (same-bounds (total (state (demand q j))) (total (state (demand r j)))) (reply-shown r (onward r k (demand q j)))
served _   j k c d q r = "not a request\n"

-- The first n numbers, if there are so many, and the rest
parted : Nat → List Nat → Maybe (Code × Code)
parted zero    ns       = just ([] , ns)
parted (suc n) []       = nothing
parted (suc n) (a ∷ ns) = parted n ns >>= λ (c , d) → just (a ∷ c , d)

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= λ ns → one ns >>= λ (j , ns) → one ns >>= λ (k , ns) → one ns >>= λ (n , ns) → parted n ns >>= λ (c , d) →
  means c >>= λ q → means d >>= λ r → just (served e j k c d q r))
  where
  answer : Maybe String → String
  answer (just s) = s
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
