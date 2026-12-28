{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E, what computes: CA30R's solves, given in parts. A client is either done, or it waits
-- with a question that costs a solve. Questions whose answer can't tell anything new are passed
-- over at once, also if nothing was given yet. So what a client looks like between two parts
-- doesn't depend on where the parts end.
--   Which questions are passed over is a parameter: CA30R's own test, or `unasked`, which also
-- passes over a triple that has an answer.
--   The limits are computed at checkpoints: when a round of CA30R's ends, and, if the client wants
-- it, after a fixed number of solves. The best ones are kept. If they meet, the client is done.
module CA31E.Resume where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; star ; others ; along-plan ; module Solve)

private variable
  n : Nat

-- The second one is looked at only if the first one doesn't say it.
_or_ _and-not_ : Bool → Bool → Bool
b or c = choose b true c
b and-not c = choose b (choose c false true) false

is-third : Var n → List (Var n × Nat) → Bool
is-third a []             = false
is-third a ((b , _) ∷ ts) = same a b or is-third a ts

data Round : Set where
  first second third : Round

questions : Family Nat n → Round → Ledger n → List (Question n)
questions ns first  = star ns
questions ns second = others ns
questions ns third  = along-plan ns

rounds : List Round
rounds = first ∷ second ∷ third ∷ []

-- Is this triple among those that were solved, in any order of its members?
answered : Ledger n → Question n → Bool
answered t (pair a b)     = false
answered t (triple a b c) = stored a b c or (stored a c b or (stored b a c or (stored b c a or (stored c a b or stored c b a))))
  where
  stored : (a b c : Var _) → Bool
  stored a b c = is-third a (thirds (look t b c))

unasked : Family Nat n → Ledger n → Question n → Bool
unasked ns t q = open-question ns t q and-not answered t q

meets : Limits → Bool
meets k = highest k ≤ᵇ lowest k

-- `period` says after how many solves, less one, there is a checkpoint inside a round. With
-- `nothing` there are only those between the rounds.
-- `ask` says whether a question is worth a solve.
module Client {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (ask : Ledger n → Question n → Bool) (period : Maybe Nat) where

  open Solve meet number xs ns using (solved ; narrower)

  data Client : Set where
    done    : Ledger n → Limits → Client
    -- What is known, the best limits, how many more solves there are before the next checkpoint,
    -- the question that comes next, those after it, and the rounds to come. A client doesn't wait
    -- if the number is known, and not for an answer that tells nothing.
    waiting : (t : Ledger n) (k : Limits) → Maybe Nat → (q : Question n) → List (Question n) → List Round →
              meets k ≡ false → ask t q ≡ true → Client

  ledger-of : Client → Ledger n
  ledger-of (done t _)                = t
  ledger-of (waiting t _ _ _ _ _ _ _) = t

  best : Client → Limits
  best (done _ k)                = k
  best (waiting _ k _ _ _ _ _ _) = k

  -- `next`: a round is over, and the limits are up to date.
  -- `go`: inside a round, up to the next question that costs something
  mutual
    next : List Round → Ledger n → Limits → Client
    next rs t k = next-if rs t k (meets k) refl

    next-if : List Round → (t : Ledger n) (k : Limits) (b : Bool) → meets k ≡ b → Client
    next-if rs       t k true  _ = done t k
    next-if []       t k false _ = done t k
    next-if (r ∷ rs) t k false u = go rs (questions ns r t) t k period u

    go : List Round → List (Question n) → (t : Ledger n) (k : Limits) → Maybe Nat → meets k ≡ false → Client
    go rs []       t k d u = next rs t (narrower k (limits ns t))
    go rs (q ∷ qs) t k d u = go-if rs q qs t k d u (ask t q) refl

    go-if : List Round → (q : Question n) → List (Question n) → (t : Ledger n) (k : Limits) → Maybe Nat → meets k ≡ false →
            (b : Bool) → ask t q ≡ b → Client
    go-if rs q qs t k d u true  o = waiting t k d q qs rs u o
    go-if rs q qs t k d u false _ = go rs qs t k d u

  -- After a solve: a checkpoint if it is time for one
  check-if : List Round → List (Question n) → (t : Ledger n) (k : Limits) (b : Bool) → meets k ≡ b → Client
  check-if rs qs t k true  _ = done t k
  check-if rs qs t k false u = go rs qs t k period u

  -- The limits are an argument here, so the compiled code computes them once.
  check : List Round → List (Question n) → Ledger n → Limits → Client
  check rs qs t k = check-if rs qs t k (meets k) refl

  onward : List Round → List (Question n) → (t : Ledger n) (k : Limits) → Maybe Nat → meets k ≡ false → Client
  onward rs qs t k nothing        u = go rs qs t k nothing u
  onward rs qs t k (just (suc d)) u = go rs qs t k (just d) u
  onward rs qs t k (just zero)    u = check rs qs t (narrower k (limits ns t))

  opened : Client
  opened = next rounds (fresh ns) (limits ns (fresh ns))

  -- The client, and how many of the solves it was given are left
  Account : Set
  Account = Client × Nat

  resume : Nat → Client → Account
  resume a       c@(done _ _)               = c , a
  resume zero    c@(waiting _ _ _ _ _ _ _ _) = c , zero
  resume (suc a) (waiting t k d q qs rs u _) = resume a (onward rs qs (solved t q) k d u)

  -- What is left goes to the next part.
  add : Nat → Account → Account
  add a (c , left) = resume (left + a) c

  add-all : List Nat → Account → Account
  add-all []       w = w
  add-all (a ∷ as) w = add-all as (add a w)

  -- The limits for what is known now, together with the best ones. They aren't kept, because
  -- otherwise it would matter when somebody looks.
  now : Client → Limits
  now c = narrower (best c) (limits ns (ledger-of c))

-- The single members are numbered once, when the client is opened, and not paid from the parts.
module Opened {X : Set} (meet : X → X → X) (number : X → Nat) (period : Maybe Nat) where

  after-parts : {n : Nat} → List Nat → Family X n → Limits
  after-parts {n} as xs = from (each number xs)
    where
    from : Family Nat n → Limits
    from ns = C.best (fst (C.add-all as (C.opened , 0)))
      where
      module C = Client meet number xs ns (unasked ns) period

module Blocks {j : Nat} = Opened {Block j} joint tuples
