{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A ticket is made for a first code without a unit, and a session is opened with a second one.
--   h    a history: how many numbers it has, and these: 0 k for k units, 1 for a pause, 2 m and m numbers for a pause and an
--        opening with that code, 3 for closing. Then how many numbers the first code has, that code, and the second one
--   a    k and n: a caller who demands k units at a time until the reply is known, and then closes, n times at most; then the codes
-- These print each reply, yes, no or the two bounds, and the units that are left. Then the end: still open, waiting, unopened or
-- closed, and the last reply of the ticket if somebody has it. For the others there are a pattern of units, how many
-- demands, how many are in a piece less one, and the codes. Each prints sums over all replies as in CA32J, and the end.
-- The pattern is 0 for no unit at all, 1 for one unit each, and 2 for one unit in each sixteenth demand.
--   G    each demand is made when the reply before it was used
--   S    the same, but the caller closes when the reply is known
--   L    all demands are put into a list first, and then demanded one at a time
--   P    this list in CA32J's pieces
--   B    this list as CA31J's batch, whose replies are used as they come
--   R    this list as CA31J's batch, and all replies are kept before the first one is used
--   I    as G, but with a pause and a new opening before each demand but the first
module CA33J.Program where

open import Kics.Base
open import Agda.Builtin.Strict using (primForce)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Program using (numbers ; one ; _>>=_)
open import CA29J.Ask
open import CA30J.Program using (means ; parted ; reply-shown)
open import CA30J.Tied
open import CA31J.Batch hiding (module Batches)
open import CA32J.Program using (User ; adding ; printing ; module Ways)
open import CA33J.Session
import CA31J.Batch
import CA32J.Pieces
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

open Desk means
open CA31J.Batch.Batches means using (batch)
open CA32J.Pieces.Streams means using (serve)
open Sessions means

------------------------------------------------------------------------
-- 1. Callers

-- Units one demand at a time: the pattern, how many more demands without a unit, and how many demands
data Pattern : Set where
  zeros each sixteenth : Pattern

next : Pattern → Nat → Nat × Nat
next zeros     m       = 0 , m
next each      m       = 1 , m
next sixteenth zero    = 1 , 15
next sixteenth (suc m) = 0 , m

module _ (p : Pattern) where

  generated until-known : Nat → Nat → Caller Nat
  generated m zero    = so-far
  generated m (suc n) = by (next p m)
    where
    by : Nat × Nat → Caller Nat
    by (k , m) = units k λ _ → generated m n
  until-known m zero    = so-far
  until-known m (suc n) = by (next p m)
    where
    go-on? : Nat → Verdict → Caller Nat
    go-on? m (between _) = until-known m n
    go-on? m _           = close
    by : Nat × Nat → Caller Nat
    by (k , m) = units k λ r → go-on? m (says r)

  -- With a pause before each demand
  reopening : Code → Nat → Nat → Caller Nat
  reopening c m zero    = so-far
  reopening c m (suc n) = by (next p m)
    where
    by : Nat × Nat → Caller Nat
    by (k , m) = pause-for c (units k λ _ → reopening c m n)

  first-then : Code → Nat → Nat → Caller Nat
  first-then c m zero    = so-far
  first-then c m (suc n) = by (next p m)
    where
    by : Nat × Nat → Caller Nat
    by (k , m) = units k λ _ → reopening c m n

  as-list : Nat → Nat → List Nat
  as-list m zero    = []
  as-list m (suc n) = by (next p m)
    where
    by : Nat × Nat → List Nat
    by (k , m) = k ∷ as-list m n

from-list : List Nat → Caller Nat
from-list []       = so-far
from-list (k ∷ ks) = units k λ _ → from-list ks

from-history : History → Caller Nat
from-history so-far          = so-far
from-history (units k h)     = units k λ _ → from-history h
from-history pause           = pause
from-history (pause-for d h) = pause-for d (from-history h)
from-history close           = close

-- k units at a time until it is known
steadily : Nat → Nat → Caller Nat
steadily k zero    = so-far
steadily k (suc n) = units k λ r → by (says r)
  where
  by : Verdict → Caller Nat
  by (between _) = steadily k n
  by _           = close

------------------------------------------------------------------------
-- 2. What is printed

ended : End → String
ended (still T)    = "still open " & reply-shown (about T) (reply-of T)
ended (waiting T)  = "waiting " & reply-shown (about T) (reply-of T)
ended (unopened T) = "unopened " & reply-shown (about T) (reply-of T)
ended closed       = "closed\n"

module _ {X : Set} (user : User X) where
  open User user

  -- Each reply is used before the caller goes on.
  used-first : {Y : Set} → X → Reply Nat → (X → Y) → Y
  used-first x r k = primForce (use x r) k

  session-shown : Code → Caller Nat → Ticket → String
  session-shown d C T = by (driven used-first short d C none T)
    where
    by : Maybe (X × End) → String
    by nothing        = "another question\n"
    by (just (x , e)) = finish x & "| " & ended e

------------------------------------------------------------------------
-- 3. Requests

pattern-of : Nat → Maybe Pattern
pattern-of 0 = just zeros
pattern-of 1 = just each
pattern-of 2 = just sixteenth
pattern-of _ = nothing

-- The first number is as large as the list is long, so the reading ends.
moves : Nat → List Nat → Maybe History
moves _       []           = just so-far
moves zero    _            = nothing
moves (suc n) (0 ∷ k ∷ ns) = moves n ns >>= λ h → just (units k h)
moves (suc n) (1 ∷ [])     = just pause
moves (suc n) (2 ∷ m ∷ ns) = parted m ns >>= λ (d , ns) → moves n ns >>= λ h → just (pause-for d h)
moves (suc n) (3 ∷ [])     = just close
moves (suc n) _            = nothing

line : List Char → String
line []       = ""
line (e ∷ cs) = whole (numbers (suc (size cs)) cs >>= λ ns → request e ns)
  where
  -- The length of the first code, that code, and the second one
  codes : List Nat → Maybe (Ticket × Code)
  codes ns = one ns >>= λ (k , ns) → parted k ns >>= λ (c , d) → issue c 0 >>= λ T → just (T , d)
  start : Pattern → Nat
  start sixteenth = 15
  start _         = 0
  with-list : List Nat → (List Nat → String) → String
  with-list ks f = primForce (all-there ks) λ _ → f ks
    where
    all-there : List Nat → Nat
    all-there []       = 0
    all-there (k ∷ ks) = primForce k λ _ → all-there ks
  many : Char → Pattern → Nat → Nat → Code → Ticket → Maybe String
  many 'G' p n l d T = just (session-shown adding d (generated p (start p) n) T)
  many 'S' p n l d T = just (session-shown adding d (until-known p (start p) n) T)
  many 'I' p n l d T = just (session-shown adding d (first-then p d (start p) n) T)
  many 'L' p n l d T = just (with-list (as-list p (start p) n) λ ks → session-shown adding d (from-list ks) T)
  many 'P' p n l d T = just (with-list (as-list p (start p) n) λ ks → W.shown (W.streamed (User.none adding) (serve short l d ks T)))
    where module W = Ways adding
  many 'B' p n l d T = just (with-list (as-list p (start p) n) λ ks → W.shown (W.batched (User.none adding) (batch short d ks T)))
    where module W = Ways adding
  many 'R' p n l d T = just (with-list (as-list p (start p) n) λ ks → W.shown (W.kept (User.none adding) (batch short d ks T)))
    where module W = Ways adding
  many _   p n l d T = nothing
  request : Char → List Nat → Maybe String
  request 'h' ns = one ns >>= λ (m , ns) → parted m ns >>= λ (ms , ns) → moves m ms >>= λ h → codes ns >>= λ (T , d) → just (session-shown printing d (from-history h) T)
  request 'a' ns = one ns >>= λ (k , ns) → one ns >>= λ (n , ns) → codes ns >>= λ (T , d) → just (session-shown printing d (steadily k n) T)
  request e   ns = one ns >>= λ (p , ns) → pattern-of p >>= λ p → one ns >>= λ (n , ns) → one ns >>= λ (l , ns) → codes ns >>= λ (T , d) → many e p n l d T
  whole : Maybe String → String
  whole (just s) = s
  whole nothing  = "not a request\n"

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
