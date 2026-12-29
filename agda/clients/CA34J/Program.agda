{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. An owner is made for a ticket without a unit.
--   r    commands, one after the other: the number of the owner's desk, how many numbers the commands have, and these; then the ticket's code.
--        A command has the desk and the turn of its handle, and then 0 m and m numbers to open with that code, 1 k for k units, 2 for a pause, 3 for closing
--   f    the desk, then three such lists: the first one's owner gets the second list, and THE SAME owner gets the third
-- These print each answer, how many commands were accepted, and the last reply of the ticket if somebody has it.
-- For the others there are CA33J's pattern of units, how many demands there are, and the code. Each prints sums over all replies,
-- how many commands were refused, and the end.
--   O    each demand is made with the handle of the answer before it
--   D    the same, but each command is delivered twice
--   L    all commands are put into a list first
--   E    as O, with a step that also works out the units granted so far
--   G    CA33J's session without an owner
module CA34J.Program where

open import Kics.Base
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)
open import Asking using (_&_)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Program using (numbers ; one ; _>>=_)
open import CA29J.Ask
open import CA29J.Program using (verdict-shown)
open import CA30J.Program using (means ; parted ; reply-shown)
open import CA30J.Tied
open import CA31J.Batch hiding (module Batches)
open import CA32J.Program using (Sums ; User ; adding)
open import CA33J.Program using (Pattern ; sixteenth ; next ; generated ; pattern-of ; session-shown)
open import CA33J.Session
open import CA34J.Owner

open Desk means
open Sessions means hiding (closed)
open Owners means

------------------------------------------------------------------------
-- 1. What is printed

why : Why → String
why not-current      = "not-current"
why over             = "over"
why another-question = "another-question"
why not-open         = "not-open"
why open-already     = "open-already"

said : Answer → String
said (done (open-now h))   = "open " & primShowNat (serial h)
said (done (answered r h)) = verdict-shown (says r) & " " & primShowNat (credit r) & " then " & primShowNat (serial h)
said (done (paused h))     = "paused " & primShowNat (serial h)
said (done closed)         = "closed"
said (refused w)           = "refused " & why w

end-shown : Holding → String
end-shown (waiting T) = "waiting " & reply-shown (about T) (reply-of T)
end-shown (in-use S)  = "still open " & reply-shown (about (at S)) (reply-of (at S))
end-shown over        = "closed\n"

answers-shown : List Answer × Owner → String
answers-shown (rs , O) = each rs & "| " & primShowNat (turn O) & " " & end-shown (holds O)
  where
  each : List Answer → String
  each []       = ""
  each (r ∷ rs) = said r & " ; " & each rs

------------------------------------------------------------------------
-- 2. Many demands

record Tally : Set where
  constructor tally
  field
    sum : Sums
    no  : Nat
open Tally

-- Worked out before the client goes on
add : {Y : Set} → Tally → Answer → (Tally → Y) → Y
add (tally s n) (done (answered r _)) k = primForce (User.use adding s r) λ s → k (tally s n)
add (tally s n) (done _)              k = k (tally s n)
add (tally s n) (refused _)           k = primForce (suc n) λ n → k (tally s n)

sums-shown : Tally × Owner → String
sums-shown (x , O) = User.finish adding (sum x) & "| " & primShowNat (no x) & " refused | " & end-shown (holds O)

-- `short` leaves the sum of all units for later, and nobody ever looks at it here. So a sum of as many parts as there were demands
-- would stay in memory. This step is equal to `short` (`primForceLemma`), and has the sum worked out.
evaluated : Step
evaluated k s = by (short k s)
  where
  by : Saved _ → Saved _
  by s = primForce (granted s) λ _ → s

module _ (p : Pattern) where

  with-handle : (Handle → Client) → Answer → Client
  with-handle f (done (open-now h))   = f h
  with-handle f (done (answered _ h)) = f h
  with-handle f _                     = enough

  once-each twice-each : Nat → Nat → Handle → Client
  once-each m zero    h = enough
  once-each m (suc n) h = by (next p m)
    where
    by : Nat × Nat → Client
    by (k , m) = send (command h (units k)) (with-handle (once-each m n))
  twice-each m zero    h = enough
  twice-each m (suc n) h = by (next p m)
    where
    by : Nat × Nat → Client
    by (k , m) = send (command h (units k)) λ r → send (command h (units k)) λ _ → with-handle (twice-each m n) r

  as-list : Nat → Nat → Nat → List Command
  as-list t m zero    = []
  as-list t m (suc n) = by (next p m)
    where
    by : Nat × Nat → List Command
    by (k , m) = command (handle 0 t) (units k) ∷ as-list (suc t) m n

from-list : List Command → Client
from-list []       = enough
from-list (C ∷ Cs) = send C λ _ → from-list Cs

------------------------------------------------------------------------
-- 3. Requests

-- The first number is as large as the list is long, so the reading ends.
commands : Nat → List Nat → Maybe (List Command)
commands _       []                   = just []
commands zero    _                    = nothing
commands (suc n) (d ∷ t ∷ 0 ∷ m ∷ ns) = parted m ns >>= λ (c , ns) → commands n ns >>= λ Cs → just (command (handle d t) (open-for c) ∷ Cs)
commands (suc n) (d ∷ t ∷ 1 ∷ k ∷ ns) = commands n ns >>= λ Cs → just (command (handle d t) (units k) ∷ Cs)
commands (suc n) (d ∷ t ∷ 2 ∷ ns)     = commands n ns >>= λ Cs → just (command (handle d t) pause ∷ Cs)
commands (suc n) (d ∷ t ∷ 3 ∷ ns)     = commands n ns >>= λ Cs → just (command (handle d t) close ∷ Cs)
commands (suc n) _                    = nothing

listed : List Nat → Maybe (List Command × List Nat)
listed ns = one ns >>= λ (m , ns) → parted m ns >>= λ (cs , ns) → commands m cs >>= λ Cs → just (Cs , ns)

line : List Char → String
line []       = ""
line (e ∷ cs) = whole (numbers (suc (size cs)) cs >>= λ ns → request e ns)
  where
  start : Pattern → Nat
  start sixteenth = 15
  start _         = 0
  forced : List Command → (List Command → String) → String
  forced Cs f = primForce (all-there Cs) λ _ → f Cs
    where
    all-there : List Command → Nat
    all-there []       = 0
    all-there (command h (units k) ∷ Cs) = primForce k λ _ → primForce (serial h) λ _ → all-there Cs
    all-there (_ ∷ Cs) = all-there Cs
  go : Step → Code → Ticket → Client → String
  go step c T P = sums-shown (talk add step (send (command (handle 0 0) (open-for c)) λ _ → P) (tally (User.none adding) 0) (fresh 0 T))
  many : Char → Pattern → Nat → Code → Ticket → Maybe String
  many 'O' p n c T = just (go short c T (once-each p (start p) n (handle 0 1)))
  many 'D' p n c T = just (go short c T (twice-each p (start p) n (handle 0 1)))
  many 'E' p n c T = just (go evaluated c T (once-each p (start p) n (handle 0 1)))
  many 'L' p n c T = just (forced (as-list p 1 (start p) n) λ Cs → go short c T (from-list Cs))
  many 'G' p n c T = just (session-shown adding c (generated p (start p) n) T)
  many _   p n c T = nothing
  request : Char → List Nat → Maybe String
  request 'r' ns = one ns >>= λ (d , ns) → listed ns >>= λ (Cs , c) → issue c 0 >>= λ T → just (answers-shown (threaded short Cs (fresh d T)))
  request 'f' ns = one ns >>= λ (d , ns) → listed ns >>= λ (As , ns) → listed ns >>= λ (Bs , ns) → listed ns >>= λ (Cs , c) → issue c 0 >>= λ T →
    just (both-sides Bs Cs (snd (threaded short As (fresh d T))))
    where
    both-sides : List Command → List Command → Owner → String
    both-sides Bs Cs O = answers-shown (threaded short Bs O) & answers-shown (threaded short Cs O)
  request e   ns = one ns >>= λ (p , ns) → pattern-of p >>= λ p → one ns >>= λ (n , c) → issue c 0 >>= λ T → many e p n c T
  whole : Maybe String → String
  whole (just s) = s
  whole nothing  = "not a request\n"

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
