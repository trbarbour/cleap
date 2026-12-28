{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R, what computes, first part: solving in parts, for any ledger, any questions and any
-- two limits that are read off the ledger. It is CA31E's client with two changes. The limits are
-- a parameter. And when the rounds are over there is a last source of questions, which is asked
-- again and again, each time with what is known by then, until it has none that is worth a solve.
--
-- The last source needs no number of rounds in advance: a client waits before each solve, so
-- between two solves the source is read once.

module CA31R.Client where

open import Kics.Base
open import CA13D.Arithmetic using (smaller)
open import CA30R.Ledger using (Limits ; from-to ; larger)
open import CA31E.Resume using (meets)

narrower : Limits → Limits → Limits
narrower (from-to l h) (from-to l′ h′) = from-to (larger l l′) (smaller h h′)

-- `ask` says whether a question is worth a solve. A round has a name, so that a waiting client
-- holds no functions.
module Clients {L Q : Set} (R : Set) (ask : L → Q → Bool) where

  data Client : Set where
    done    : L → Limits → Client
    -- What is known, the best limits, how many more solves there are before the next checkpoint,
    -- the question that comes next, those after it, and the rounds to come. A client doesn't wait
    -- if the number is known, and not for an answer that tells nothing.
    waiting : (t : L) (k : Limits) → Maybe Nat → (q : Q) → List Q → List R → meets k ≡ false → ask t q ≡ true → Client

  ledger-of : Client → L
  ledger-of (done t _)                = t
  ledger-of (waiting t _ _ _ _ _ _ _) = t

  best : Client → Limits
  best (done _ k)                = k
  best (waiting _ k _ _ _ _ _ _) = k

  -- The first question that is worth a solve, and those after it
  data Next (t : L) : Set where
    none  : Next t
    found : (q : Q) → List Q → ask t q ≡ true → Next t

  mutual

    search : (t : L) → List Q → Next t
    search t []       = none
    search t (q ∷ qs) = search-if t q qs (ask t q) refl

    search-if : (t : L) (q : Q) → List Q → (b : Bool) → ask t q ≡ b → Next t
    search-if t q qs true  o = found q qs o
    search-if t q qs false _ = search t qs

  -- `period` says after how many solves, less one, there is a checkpoint inside a round. With
  -- `nothing` there are only those between the rounds.
  module Between (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) where

    -- The rounds are over, and the limits are up to date.
    finish : (t : L) (k : Limits) → meets k ≡ false → Next t → Client
    finish t k u none           = done t k
    finish t k u (found q qs o) = waiting t k period q qs [] u o

    -- `next`: a round is over, and the limits are up to date.
    -- `go`: inside a round
    mutual

      next : List R → L → Limits → Client
      next rs t k = next-if rs t k (meets k) refl

      next-if : List R → (t : L) (k : Limits) (b : Bool) → meets k ≡ b → Client
      next-if rs       t k true  _ = done t k
      next-if []       t k false u = finish t k u (search t (last t))
      next-if (r ∷ rs) t k false u = go rs t k period u (search t (questions r t))

      go : List R → (t : L) (k : Limits) → Maybe Nat → meets k ≡ false → Next t → Client
      go rs t k d u none           = next rs t (narrower k (bounds t))
      go rs t k d u (found q qs o) = waiting t k d q qs rs u o

    -- After a solve: a checkpoint if it is time for one
    check-if : List R → List Q → (t : L) (k : Limits) (b : Bool) → meets k ≡ b → Client
    check-if rs qs t k true  _ = done t k
    check-if rs qs t k false u = go rs t k period u (search t qs)

    -- The limits are an argument here, so the compiled code computes them once.
    check : List R → List Q → L → Limits → Client
    check rs qs t k = check-if rs qs t k (meets k) refl

    onward : List R → List Q → (t : L) (k : Limits) → Maybe Nat → meets k ≡ false → Client
    onward rs qs t k nothing        u = go rs t k nothing u (search t qs)
    onward rs qs t k (just (suc d)) u = go rs t k (just d) u (search t qs)
    onward rs qs t k (just zero)    u = check rs qs t (narrower k (bounds t))

    opened : List R → L → Client
    opened rs t = next rs t (bounds t)

    -- The client, and how many of the solves it was given are left
    Account : Set
    Account = Client × Nat

    -- Only here a question is answered.
    module Given (solve : L → Q → L) where

      resume : Nat → Client → Account
      resume a       c@(done _ _)               = c , a
      resume zero    c@(waiting _ _ _ _ _ _ _ _) = c , zero
      resume (suc a) (waiting t k d q qs rs u _) = resume a (onward rs qs (solve t q) k d u)

      -- What is left goes to the next part.
      add : Nat → Account → Account
      add a (c , left) = resume (left + a) c

      add-all : List Nat → Account → Account
      add-all []       w = w
      add-all (a ∷ as) w = add-all as (add a w)

    -- The limits for what is known now, together with the best ones. They aren't kept, because
    -- otherwise it would matter when somebody looks.
    now : Client → Limits
    now c = narrower (best c) (bounds (ledger-of c))
