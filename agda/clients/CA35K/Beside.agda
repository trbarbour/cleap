{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K, what computes, first part: a second source of questions beside a client of CA31R, for any ledger. It has a queue of its
-- own, and the client's rounds don't know of it. Both write into one ledger. Whoever drives them says whose turn it is and how many
-- solves it may take.
--   The queue is read from the front. A question that isn't worth a solve any more is dropped: that is a wasted read. The first one
-- that is worth a solve is paid. Then the client goes on from the same place with the new ledger. It reads the limits again,
-- and looks again whether the question for which it waits is still worth a solve.
--   `solve` is how the client puts an answer into the ledger, and `pay` is how it is done for the queue.

module CA35K.Beside where

open import Kics.Base
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client
open import CA31R.Splits using (bill)

module Two {L Q R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L) where
  open Clients R ask public
  open Between bounds questions last period public
  open Given solve public

  -- The same client with another ledger. If it was done, it may ask its last source again.
  with-ledger : L → Client → Client
  with-ledger t (done _ k)                  = next [] t (narrower k (bounds t))
  with-ledger t (waiting _ k _ q qs rs _ _) = check rs (q ∷ qs) t (narrower k (bounds t))

  data Turn : Set where
    first  : Nat → Turn      -- so many solves for the client
    second : Nat → Turn      -- so many for the queue
    offer  : List Q → Turn   -- more questions at the end of the queue

  record State : Set where
    constructor state
    field
      client   : Client
      queue    : List Q
      paid     : List Q      -- by both, the earliest first
      drawn    : Nat         -- how many of these come from the queue
      wasted   : Nat         -- questions of the queue that weren't worth a solve when they were read
      returned : Nat         -- solves that nobody had a use for
  open State public

  -- The front of the queue: how many are dropped, and then the first one that is worth a solve
  data Front (t : L) : Set where
    none-left : Nat → Front t
    then-pay  : Nat → (q : Q) → List Q → ask t q ≡ true → Front t

  one-dropped : {t : L} → Front t → Front t
  one-dropped (none-left w)       = none-left (suc w)
  one-dropped (then-pay w q qs o) = then-pay (suc w) q qs o

  mutual

    front : (t : L) → List Q → Front t
    front t []       = none-left 0
    front t (q ∷ qs) = front-if t q qs (ask t q) refl

    front-if : (t : L) (q : Q) → List Q → (b : Bool) → ask t q ≡ b → Front t
    front-if t q qs true  o = then-pay 0 q qs o
    front-if t q qs false _ = one-dropped (front t qs)

  -- Nothing is read without a solve to spend, nor when the number is known.
  mutual

    draw : Nat → State → State
    draw zero    s = s
    draw (suc a) s = draw-if a s (meets (best (client s)))

    draw-if : Nat → State → Bool → State
    draw-if a (state c qs ps d w l) true  = state c qs ps d w (l + suc a)
    draw-if a (state c qs ps d w l) false = drawing a c ps d w l (front (ledger-of c) qs)

    drawing : Nat → (c : Client) → List Q → (d w l : Nat) → Front (ledger-of c) → State
    drawing a c ps d w l (none-left k)       = state c [] ps d (w + k) (l + suc a)
    drawing a c ps d w l (then-pay k q qs _) = draw a (state (with-ledger (pay (ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l)

  solo : Nat → State → State
  solo a (state c qs ps d w l) = by (resume a c)
    where
    by : Client × Nat → State
    by (c′ , a′) = state c′ qs (ps ++ bill ask bounds questions last period solve a c) d w (l + a′)

  turn : Turn → State → State
  turn (first a)  s                       = solo a s
  turn (second a) s                       = draw a s
  turn (offer rs) (state c qs ps d w l) = state c (qs ++ rs) ps d w l

  run : List Turn → State → State
  run []       s = s
  run (w ∷ ws) s = run ws (turn w s)

  -- Nothing is offered, and nothing is paid yet.
  alone : Client → State
  alone c = state c [] [] 0 0 0
