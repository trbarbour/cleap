{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. As in CA31J's program there are two questions and a list of units. A ticket is made for
-- the first question without a unit, and the units are demanded from it with the code of the second one:
--   p    in pieces, each used and let go before the next one is asked for
--   r    in one batch, and all replies are worked out and kept before the first one is used
--   b    in one batch, whose replies are used as they come
--   i    each piece as a batch of its own, which compares the code again
--   g    stopped after m pieces, and gone on from that ticket in pieces again
--   s    only the first m pieces
--   w    wrong on purpose: `g`, but gone on from the ticket of the start
-- A small letter prints each reply: yes, no or the two bounds, and the units that are left. A capital prints sums over all
-- replies: how many are yes, how many no, the lower and the upper bounds of the others, and the units left. Then
-- the last reply whole. The numbers: demands in a piece less one, m, how many units there are, the units, how
-- many numbers the first code has, that code, and the second one.
module CA32J.Program where

open import Kics.Base
open import Agda.Builtin.Strict using (primForce)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Interval using (_to_)
open import CA23F.Program using (numbers ; one ; _>>=_)
open import CA29J.Ask
open import CA29J.Program using (verdict-shown)
open import CA30J.Program using (means ; parted ; reply-shown)
open import CA30J.Tied
open import CA31J.Batch
open import CA32J.Exact using (first-pieces ; other-pieces ; together)
open import CA32J.Pieces
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

open Desk means
open Batches means
open Streams means

------------------------------------------------------------------------
-- 1. Two ways to use replies

record User (X : Set) : Set where
  field
    none   : X
    use    : X → Reply Nat → X
    finish : X → String
open User

record Sums : Set where
  constructor sums
  field yes no lower upper left : Nat

-- Each sum is worked out before the next reply is looked at.
adding : User Sums
none   adding = sums 0 0 0 0 0
use    adding (sums y n l u c) r = by (says r)
  where
  strict : Nat → Nat → Nat → Nat → Nat → Sums
  strict y n l u c = primForce y λ y → primForce n λ n → primForce l λ l → primForce u λ u → primForce c λ c → sums y n l u c
  by : Verdict → Sums
  by reached            = strict (suc y) n l u (c + credit r)
  by missed             = strict y (suc n) l u (c + credit r)
  by (between (a to b)) = strict y n (l + a) (u + b) (c + credit r)
finish adding (sums y n l u c) = primShowNat y & " " & primShowNat n & " " & primShowNat l & " " & primShowNat u & " " & primShowNat c & " "

printing : User (String → String)
none   printing        = λ s → s
use    printing before r = λ s → before (verdict-shown (says r) & " " & primShowNat (credit r) & " " & s)
finish printing before = before ""

------------------------------------------------------------------------
-- 2. The ways to ask

module Ways {X : Set} (user : User X) where

  all : X → List (Reply Nat) → X
  all x []       = x
  all x (r ∷ rs) = primForce (use user x r) λ x → all x rs

  ended : X → Ticket → String
  ended x T = finish user x & "| " & reply-shown (about T) (reply-of T)

  -- What was used, and the ticket
  Used : Set
  Used = Maybe (X × Ticket)

  shown : Used → String
  shown nothing        = "another question\n"
  shown (just (x , T)) = ended x T

  -- The replies of a piece are used, and then nobody has them any more.
  through : (T : Ticket) → X → Saved (about T) → Pieces (about T) → X × Ticket
  through T x s end            = x , ticket (code T) (about T) (coded T) s
  through T x _ (piece rs s p) = primForce (all x rs) λ x → through T x s p

  streamed : X → Maybe Stream → Used
  streamed x nothing             = nothing
  streamed x (just (stream T p)) = just (through T x (held T) p)

  batched kept : X → Maybe Served → Used
  batched x nothing              = nothing
  batched x (just (served rs T)) = just (all x rs , T)
  kept x nothing              = nothing
  kept x (just (served rs T)) = primForce (worked-out rs) λ _ → just (all x rs , T)
    where
    worked-out : List (Reply Nat) → Sums
    worked-out = go (none adding)
      where
      go : Sums → List (Reply Nat) → Sums
      go z []       = z
      go z (r ∷ rs) = primForce (use adding z r) λ z → go z rs

  each-checked : Code → List (List Nat) → X → Ticket → Used
  each-checked c []         x T = just (x , T)
  each-checked c (ks ∷ kss) x T = batched x (batch short c ks T) >>= λ (x , T) → each-checked c kss x T

  module _ (n m : Nat) (c : Code) (ks : List Nat) where

    first later : List Nat
    first = together (first-pieces m (in-pieces n ks))
    later = together (other-pieces m (in-pieces n ks))

    stop : Ticket → Used
    stop T = streamed (none user) (serve short n c first T)

    way : Char → Ticket → String
    way 'p' T = shown (streamed (none user) (serve short n c ks T))
    way 'r' T = shown (kept (none user) (batch short c ks T))
    way 'b' T = shown (batched (none user) (batch short c ks T))
    way 'i' T = shown (each-checked c (in-pieces n ks) (none user) T)
    way 's' T = by (serve short n c ks T)
      where
      by : Maybe Stream → String
      by nothing  = shown nothing
      by (just S) = shown (batched (none user) (just (stopped m S)))
    way 'g' T = shown (stop T >>= λ (x , U) → streamed x (serve short n c later U))
    way 'w' T = shown (stop T >>= λ (x , _) → streamed x (serve short n c later T))
    way _   T = "not a request\n"

small : Char → Maybe Char
small 'P' = just 'p'
small 'R' = just 'r'
small 'B' = just 'b'
small 'I' = just 'i'
small 'S' = just 's'
small 'G' = just 'g'
small _   = nothing

line : List Char → String
line []       = ""
line (e ∷ cs) = whole (numbers (suc (size cs)) cs >>= λ ns → one ns >>= λ (n , ns) → one ns >>= λ (m , ns) → one ns >>= λ (k , ns) → parted k ns >>= λ (ks , ns) →
  one ns >>= λ (k , ns) → parted k ns >>= λ (c , d) → means d >>= λ _ → issue c 0 >>= λ T → just (by n m d ks T (small e)))
  where
  by : Nat → Nat → Code → List Nat → Ticket → Maybe Char → String
  by n m d ks T nothing  = Ways.way printing n m d ks e T
  by n m d ks T (just e) = Ways.way adding n m d ks e T
  whole : Maybe String → String
  whole (just s) = s
  whole nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
