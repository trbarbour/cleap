{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, closed cases with numbers written by hand. CA37D's four blocks that one solve cuts into two regions, now with a queue for each region. Then which queues are
-- kept after an answer: here they have marks that no ledger says, so a queue that was worked out again has lost its mark. In the end a family of
-- which a caller who looks late knows less. Members are written as their places, the oldest one as 0.
module CA37S.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Spend using (Question ; pair)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA33F.Tail using (Known ; Asked ; question)
open import CA36D.Controls using () renaming (places to named)
open import CA37D.Client using (tail-of)
open import CA37D.Controls using (two-and-two)
open import CA37D.Turns using (Region ; in-rotation ; paid-for ; booked ; places)
open import CA37H.Paced using (Pace ; waiting ; passing ; each-of ; doubled ; Force)
open import CA37S.Client using (module Queueing)
open import CA37S.Queues

private variable
  j n : Nat

plainly : Force
plainly x f = f x

------------------------------------------------------------------------
-- 1. A split

-- What is published, what the last look read, and the queues: members, limits, what was paid for them, and if there is something to ask
record Shown : Set where
  constructor shown
  field
    so-far now : Limits
    probes     : Nat
    each-one   : List (List Nat × (Limits × (Nat × Bool)))

module With (as : Family (Block j) n) (steps : List Step) (last : Known n → List (Asked n)) (period : Maybe Nat) (pace : Pace) where
  open Queueing plainly if-gaining in-rotation last joint tuples as (each tuples as) steps period hiding (Next ; next)

  after : (parts : List Nat) → Shown
  after parts = view (publish-all parts (begin-publishing pace (Zeros.proved by-position as (all-pairs n)) 9))
    where
    view : Publishing → Shown
    view (publishing (running _ w@(queued s ws) _) k) = shown k (queue-limits w) (probed s) (told ws)
      where
      to-ask : {m : Nat} → Next m → Bool
      to-ask nothing-open = false
      to-ask (next _ _)   = true
      told : List (Queue _) → List (List Nat × (Limits × (Nat × Bool)))
      told []                = []
      told (queue g k q ∷ ws) = (named g , k , paid-for (booked (place s)) g , to-ask q) ∷ told ws

  -- What the pace is then: how many solves it passes over, and how many between two turns from then on
  pace-after : (parts : List Nat) → Pace
  pace-after parts = of (its-run (publish-all parts (begin-publishing pace (Zeros.proved by-position as (all-pairs n)) 9)))
    where
    of : Running → Pace
    of (running p _ _) = p

module Four = With two-and-two [] (λ _ → []) (just 0)

-- After four solves there is one queue, and after the fifth there are two. Each part has the payments for its own members. The older one still has something to ask.
before-the-split : Four.after waiting (4 ∷ []) ≡ shown (from-to 20 28) (from-to 20 28) 4 ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 20 28 , 4 , true) ∷ [])
before-the-split = refl

two-queues : List (List Nat × (Limits × (Nat × Bool)))
two-queues = (3 ∷ 2 ∷ [] , from-to 12 12 , 1 , false) ∷ (1 ∷ 0 ∷ [] , from-to 8 16 , 4 , true) ∷ []

at-the-split : Four.after waiting (5 ∷ []) ≡ shown (from-to 20 28) (from-to 20 28) 5 two-queues
at-the-split = refl

-- The same with a look after each solve, and if the queues are brought up to date after each second one
with-more-looks : Four.after waiting (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) ≡ Four.after waiting (5 ∷ [])
with-more-looks = refl

at-a-pace : Four.after (each-of 2) (5 ∷ []) ≡ Four.after waiting (5 ∷ [])
at-a-pace = refl

-- The queues are brought up to date after each second solve, or after the solves 1, 3, 7 and so on.
its-pace : (Four.pace-after (each-of 2) (4 ∷ []) ≡ passing 1 1 false) × ((Four.pace-after (each-of 2) (5 ∷ []) ≡ passing 0 1 false) ×
           ((Four.pace-after doubled (3 ∷ []) ≡ passing 3 3 true) × (Four.pace-after doubled (5 ∷ []) ≡ passing 1 3 true)))
its-pace = refl , refl , refl , refl

in-the-end : Four.after waiting (9 ∷ []) ≡ shown (from-to 24 24) (from-to 24 24) 6 ((3 ∷ 2 ∷ [] , from-to 12 12 , 1 , false) ∷ (1 ∷ 0 ∷ [] , from-to 12 12 , 5 , false) ∷ [])
in-the-end = refl

------------------------------------------------------------------------
-- 2. Which queues are kept. The two queues after the split get marks: limits that no ledger says.

module Marked where
  open Queueing plainly if-gaining in-rotation (λ _ → []) joint tuples two-and-two (each tuples two-and-two) [] (just 0) hiding (Next ; next)

  five-solves : State
  five-solves = fst (spend 5 (opening (Zeros.proved by-position two-and-two (all-pairs 4)) 9))

  newer older : Region 4
  newer = inl tt ∷ inr (inl tt) ∷ []
  older = inr (inr (inl tt)) ∷ inr (inr (inr (inl tt))) ∷ []

  marked : List (Queue 4)
  marked = queue newer (from-to 1 2) nothing-open ∷ queue older (from-to 3 4) nothing-open ∷ []

  limits-after : Question 4 → List (Queue 4) → List (List Nat × Limits)
  limits-after q ws = told (after-answer if-gaining (each tuples two-and-two) (its-known five-solves) (its-known five-solves) (places (place five-solves)) q ws)
    where
    told : List (Queue 4) → List (List Nat × Limits)
    told []                 = []
    told (queue g k _ ∷ ws) = (named g , k) ∷ told ws
open Marked

-- An answer about the older region works out its queue again. The other one keeps its mark.
only-the-one-asked : limits-after (pair (inr (inr (inl tt))) (inr (inr (inr (inl tt))))) marked ≡ (3 ∷ 2 ∷ [] , from-to 1 2) ∷ (1 ∷ 0 ∷ [] , from-to 8 16) ∷ []
only-the-one-asked = refl

-- A question with members of both is about neither queue alone. Here the pair was empty before, so the regions are read again. Both are as they were and are kept.
both-kept : limits-after (pair (inl tt) (inr (inr (inl tt)))) marked ≡ (3 ∷ 2 ∷ [] , from-to 1 2) ∷ (1 ∷ 0 ∷ [] , from-to 3 4) ∷ []
both-kept = refl

-- From the one queue before the split nothing is taken.
none-of-the-whole : limits-after (pair (inl tt) (inr (inr (inl tt)))) (queue (inl tt ∷ inr (inl tt) ∷ inr (inr (inl tt)) ∷ inr (inr (inr (inl tt))) ∷ []) (from-to 5 6) nothing-open ∷ [])
                    ≡ (3 ∷ 2 ∷ [] , from-to 12 12) ∷ (1 ∷ 0 ∷ [] , from-to 8 16) ∷ []
none-of-the-whole = refl

------------------------------------------------------------------------
-- 3. A later reading can say less. Five blocks on three bits show all eight tuples.

private
  x y z : Var 3
  x = inl tt
  y = inr (inl tt)
  z = inr (inr (inl tt))

  on : List (Atom 3) → Block 3
  on cs = block 3 (((tt , z) , y) , x) cs

five : Family (Block 3) 5
five = ((((tt , on (x is false ∷ [])) , on (x is false ∷ y is false ∷ [])) , on (x is true ∷ z is false ∷ [])) , on (y is false ∷ z is true ∷ [])) , on (y is true ∷ z is true ∷ [])

-- The client asks itself, and looks at its own limits only between its rounds.
module Late = With five upper-first (tail-of if-gaining (each tuples five)) nothing waiting

limits-of : Shown → Limits × Limits
limits-of (shown so-far now _ _) = so-far , now

-- After the second solve the reading is 8 to 10, and after the third one it is 7 to 8: the lower limit has become worse.
after-two : limits-of (Late.after (2 ∷ [])) ≡ (from-to 8 10 , from-to 8 10)
after-two = refl

only-after-three : limits-of (Late.after (3 ∷ [])) ≡ (from-to 7 8 , from-to 7 8)
only-after-three = refl

-- A caller who has looked both times knows the number, which neither of the two readings says.
after-both : limits-of (Late.after (2 ∷ 1 ∷ [])) ≡ (from-to 8 8 , from-to 7 8)
after-both = refl
