{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K, closed cases with numbers written by hand. The families are CA33D's six planes and CA32D's four blocks that
-- share a tuple. Each question is written as the places of its members, the oldest member as 0.
module CA35K.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Controls using (four-bits)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33D.Controls using (planes)
open import CA33F.Tail using (Asked ; plain)
open import CA34H.Cliques using (Four ; four)
open import CA34K.Controls using (each-members ; parallel ; pairs-first)
open import CA34S.Certificate using (module Stopping)
open import CA35K.Queue
open import CA35K.Record using (Kept-under ; one-order ; all-orders)
open import CA35K.Right

private variable
  j n : Nat

record Seen : Set where
  constructor seen
  field
    between              : Limits
    queued unused left   : Nat              -- paid from the queue, read in vain, and still in the queue
    back                 : Nat
    solved               : List (List Nat)  -- by both, the earliest first

-- A look after each round
module With (how : Kept-under) (as : Family (Block j) n) (zs : Hints n) where
  open Queued how if-gaining 0 joint tuples as (each tuples as) upper-first between-rounds public

  after-turns : List Turn → Seen
  after-turns ws = by (after zs ws)
    where
    by : State → Seen
    by s = seen (best (client s)) (drawn s) (wasted s) (size (queue s)) (returned s) (each-members (paid s))

p₀ p₁ p₂ p₃ p₄ p₅ : Var 6
p₅ = inl tt
p₄ = inr (inl tt)
p₃ = inr (inr (inl tt))
p₂ = inr (inr (inr (inl tt)))
p₁ = inr (inr (inr (inr (inl tt))))
p₀ = inr (inr (inr (inr (inr (inl tt)))))

module P = With all-orders planes no-zeros
module Z = With all-orders planes parallel

private
  -- The six triples that the client needs. Each has one plane of each direction: 0, 1 and 2 are parallel, 3 and 4 are too, and 5 crosses them all.
  of-client : List (List Nat)
  of-client = (0 ∷ 4 ∷ 5 ∷ []) ∷ (0 ∷ 3 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ []

  every-order : Var 6 → Var 6 → Var 6 → List (Asked 6)
  every-order a b c = plain (triple a b c) ∷ plain (triple b c a) ∷ plain (triple c a b) ∷ plain (triple c b a) ∷ plain (triple b a c) ∷ plain (triple a c b) ∷ []

  one-group : List (Four 6)
  one-group = four p₀ p₃ p₅ p₁ ∷ []

------------------------------------------------------------------------
-- 1. Whose turn comes first

-- The client first, with more than it needs. Then the queue isn't read at all, and all of its credit comes back.
client-first : P.after-turns (P.all-of one-group ∷ P.first 40 ∷ P.second 9 ∷ []) ≡ seen (from-to 58 58) 0 0 4 28 (pairs-first ++ of-client)
client-first = refl

-- The queue first. It pays all four triples, since nothing is known. Two of them have the parallel planes 0 and 1, so the client
-- would never have needed them. It needs the other two and doesn't pay them again. So both together pay 23 and not 21.
queue-first : P.after-turns (P.all-of one-group ∷ P.second 9 ∷ P.first 40 ∷ []) ≡
              seen (from-to 58 58) 4 0 0 26 (((0 ∷ 3 ∷ 5 ∷ []) ∷ (0 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 1 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ [])
              ++ (pairs-first ++ ((0 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ [])))
queue-first = refl

-- The client pays the pairs after the triples were queued, and finds out that 0 and 1 share nothing. That makes two queued triples free: they are
-- read in vain and dropped. The other two are paid, and the client goes on without them: 21 altogether.
zero-found-later : P.after-turns (P.all-of one-group ∷ P.first 15 ∷ P.second 9 ∷ P.first 40 ∷ []) ≡
                   seen (from-to 58 58) 2 2 0 43 (pairs-first ++ ((0 ∷ 3 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ (0 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ []))
zero-found-later = refl

-- The client waits for the triple of 0, 4 and 5, and the queue pays it, under another order. The client passes it.
waited-for : P.after-turns (P.offer (every-order p₀ p₄ p₅) ∷ P.first 15 ∷ P.second 1 ∷ P.first 5 ∷ []) ≡ seen (from-to 58 58) 1 0 5 0 (pairs-first ++ of-client)
waited-for = refl

------------------------------------------------------------------------
-- 2. The same members again

-- In all six orders: one is paid, and five are read in vain.
six-orders : P.after-turns (P.offer (every-order p₀ p₃ p₅) ∷ P.second 6 ∷ []) ≡ seen (from-to 16 96) 1 5 0 5 ((0 ∷ 3 ∷ 5 ∷ []) ∷ [])
six-orders = refl

-- Two groups that share three members, once with the repetition and once without it
private
  overlapping : List (Four 6)
  overlapping = four p₀ p₃ p₅ p₂ ∷ four p₄ p₅ p₃ p₀ ∷ []

  seven : List (List Nat)
  seven = (0 ∷ 3 ∷ 5 ∷ []) ∷ (0 ∷ 2 ∷ 3 ∷ []) ∷ (0 ∷ 2 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ (3 ∷ 4 ∷ 5 ∷ []) ∷ (0 ∷ 4 ∷ 5 ∷ []) ∷ (0 ∷ 3 ∷ 4 ∷ []) ∷ []

in-both-groups : (P.after-turns (P.all-of overlapping ∷ P.second 9 ∷ []) ≡ seen (from-to 16 96) 7 1 0 2 seven) × (P.after-turns (P.once-each overlapping ∷ P.second 9 ∷ []) ≡ seen (from-to 16 96) 7 0 0 2 seven)
in-both-groups = refl , refl

------------------------------------------------------------------------
-- 3. What is known at the start: the four pairs of parallel planes are empty. The two triples with 0 and 1 are free from the first read
-- on, and the second group has the same members in another order. Nothing known is paid.

known-before : Z.after-turns (Z.all-of (four p₀ p₃ p₅ p₁ ∷ four p₅ p₁ p₃ p₀ ∷ []) ∷ Z.second 9 ∷ Z.first 40 ∷ []) ≡
               seen (from-to 58 58) 2 6 0 32 ((0 ∷ 3 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ (4 ∷ 5 ∷ []) ∷ (3 ∷ 5 ∷ []) ∷ (2 ∷ 5 ∷ []) ∷ (1 ∷ 5 ∷ []) ∷ (0 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ []) ∷ (1 ∷ 4 ∷ []) ∷ (0 ∷ 4 ∷ [])
                 ∷ (2 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ []) ∷ (0 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ [])
known-before = refl

------------------------------------------------------------------------
-- 4. Credit in parts, some of them empty. And a queue that is filled in the middle

in-parts : P.after-turns (P.all-of one-group ∷ P.first 7 ∷ P.first 8 ∷ P.second 1 ∷ P.second 0 ∷ P.second 8 ∷ P.first 40 ∷ []) ≡ P.after-turns (P.all-of one-group ∷ P.first 15 ∷ P.second 9 ∷ P.first 40 ∷ [])
in-parts = refl

filled-late : P.after-turns (P.second 3 ∷ P.first 15 ∷ P.all-of one-group ∷ P.second 9 ∷ P.first 40 ∷ []) ≡
              seen (from-to 58 58) 2 2 0 46 (pairs-first ++ ((0 ∷ 3 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ (0 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ []))
filled-late = refl

------------------------------------------------------------------------
-- 5. Four blocks that share a tuple. The client can't get the number, so everything open is paid: 6 pairs and 4 triples, two of these by the
-- queue. In the end the queue finds its other two paid.

module B = With all-orders four-bits no-zeros

no-number : B.after-turns (B.all-of (four (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inr (inl tt)) (inl tt) ∷ []) ∷ B.second 2 ∷ B.first 20 ∷ B.second 5 ∷ []) ≡
            seen (from-to 14 16) 2 2 0 17 ((0 ∷ 1 ∷ 2 ∷ []) ∷ (0 ∷ 1 ∷ 3 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ []) ∷ (1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ (1 ∷ 2 ∷ 3 ∷ []) ∷ (0 ∷ 2 ∷ 3 ∷ []) ∷ [])
no-number = refl

------------------------------------------------------------------------
-- 6. The order under which an answer is kept. Four blocks of three bits show 7 rows together. The client alone has the number after 8 solves.
-- If the queue comes first and its answers are kept under its own order only, all 10 questions are paid and the limits end at 6 and 8: they
-- look for a triple under another order, and nobody pays for it again. Kept under all orders, the same 10 solves give the number.

private
  three-bits : _ → Block 3
  three-bits cs = block 3 (((tt , inr (inr (inl tt))) , inr (inl tt)) , inl tt) cs

seven-rows : Family (Block 3) 4
seven-rows = (((tt , three-bits (inl tt ≐ inr (inl tt) ∷ [])) , three-bits (inr (inr (inl tt)) ≢ inr (inl tt) ∷ [])) , three-bits (inl tt ≐ inr (inl tt) ∷ [])) , three-bits (inl tt is false ∷ [])

module One = With one-order seven-rows no-zeros
module All = With all-orders seven-rows no-zeros

its-group : List (Four 4)
its-group = four (inr (inr (inl tt))) (inl tt) (inr (inl tt)) (inr (inr (inr (inl tt)))) ∷ []

kept-in-one-order : (Seen.between (One.after-turns (One.first 20 ∷ [])) ≡ from-to 7 7) × ((Seen.between (One.after-turns (One.all-of its-group ∷ One.second 9 ∷ One.first 20 ∷ [])) ≡ from-to 6 8) ×
                    (Seen.back (One.after-turns (One.all-of its-group ∷ One.second 9 ∷ One.first 20 ∷ [])) ≡ 19))
kept-in-one-order = refl , refl , refl

kept-in-all-orders : (Seen.between (All.after-turns (All.all-of its-group ∷ All.second 9 ∷ All.first 20 ∷ [])) ≡ from-to 7 7) ×
                     (Seen.solved (All.after-turns (All.all-of its-group ∷ All.second 9 ∷ All.first 20 ∷ [])) ≡ Seen.solved (One.after-turns (One.all-of its-group ∷ One.second 9 ∷ One.first 20 ∷ [])))
kept-in-all-orders = refl , refl
