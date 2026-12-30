{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, what computes, first part: a client of CA31R with a certificate that may pay for questions of its own, for any
-- ledger and any certificate. The client goes first, with its own questions and limits. Only when it has no question any more
-- and its limits don't meet, the certificate is read. It either tells how it stands, or names one question: a probe. Probes are
-- paid from the same credit, but there is a budget for them, and without a budget there are none. After each probe the client looks at
-- its limits again and goes on if it has a new question.
--   The certificate is read when the client is done, and between two solves nothing is done twice. So how the credit is
-- divided can't matter.

module CA35S.Probes where

open import Kics.Base
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client
open import CA35K.Beside using (module Two)

-- What a certificate says: here `P` is where it stands, and `V t` what it can tell in the end about the ledger t.
data Look {L Q : Set} (ask : L → Q → Bool) (P : Set) (V : L → Set) (t : L) : Set where
  told  : V t → Look ask P V t
  probe : (q : Q) → ask t q ≡ true → P → Look ask P V t      -- and where it stands after the answer

module Probing {L Q R P : Set} {V : L → Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L)
               (look-for : (t : L) → P → Look ask P V t) where
  open Clients R ask public
  open Between bounds questions last period public
  open Given solve public
  open Two ask bounds questions last period solve pay public using (with-ledger)

  record State : Set where
    constructor state
    field
      client : Client
      place  : P
      budget : Nat         -- how many probes may still be paid
      probed : Nat         -- how many were
      paid   : List Q      -- by both, the latest first
  open State public

  -- So many solves. The second number is how many are left.
  mutual

    spend : Nat → State → State × Nat
    spend zero    s                                                = s , zero
    spend (suc a) (state (waiting t k d q qs rs u _) p b n ps) = spend a (state (onward rs qs (solve t q) k d u) p b n (q ∷ ps))
    spend (suc a) (state (done t k) p b n ps)                   = probes a t k p b n ps (meets k)

    probes : Nat → (t : L) (k : Limits) → P → (budget probed : Nat) → List Q → Bool → State × Nat
    probes a t k p b       n ps true  = state (done t k) p b n ps , suc a
    probes a t k p zero    n ps false = state (done t k) p zero n ps , suc a
    probes a t k p (suc b) n ps false = probed-with a t k p b n ps (look-for t p)

    probed-with : Nat → (t : L) (k : Limits) → P → (budget probed : Nat) → List Q → Look ask P V t → State × Nat
    probed-with a t k p b n ps (told _)       = state (done t k) p (suc b) n ps , suc a
    probed-with a t k p b n ps (probe q _ p′) = spend a (state (with-ledger (pay t q) (done t k)) p′ b (suc n) (q ∷ ps))

  -- What is left goes to the next part.
  spend-more : Nat → State × Nat → State × Nat
  spend-more a (s , left) = spend (left + a) s

  spend-all : List Nat → State × Nat → State × Nat
  spend-all []       w = w
  spend-all (a ∷ as) w = spend-all as (spend-more a w)

  begin : Client → P → Nat → State
  begin c p b = state c p b 0 []
