{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E, closed cases with numbers written by hand, and wrong ways to go on.
module CA31E.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var)
open import CA18H.Lists using (total)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; none ; x-true ; h-true ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Controls using (only-0 ; only-1)
open import CA30E.Grow using (each)
open import CA30R.Controls using (one ; seen)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; module Solve)
open import CA31E.Resume

private variable
  j n : Nat

between-rounds every-solve : Maybe Nat
between-rounds = nothing
every-solve    = just 0

module Of (as : Family (Block j) n) (period : Maybe Nat) where
  open Client joint tuples as (each tuples as) (unasked (each tuples as)) period public

  start : Account
  start = opened , 0

-- After each part: the best limits, and what is left
after : Maybe Nat → List Nat → Family (Block j) n → List (Limits × Nat)
after period parts as = along parts start
  where
  open Of as period
  along : List Nat → Account → List (Limits × Nat)
  along []       (c , left) = (best c , left) ∷ []
  along (a ∷ as) (c , left) = (best c , left) ∷ along as (add a (c , left))

------------------------------------------------------------------------
-- 1. The images {0}, {1} and {0}, with 2 numbers in the union. CA30R from the start again with
-- one solve more gives a smaller lower limit. The client never does. If it looks after every
-- solve, it knows the number after two. CA30R needs three.

a-b-a : Family (Block 1) 3
a-b-a = three only-0 only-1 only-0

fresh-falls : seen (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) a-b-a ≡ from-to 1 3 ∷ from-to 2 3 ∷ from-to 1 2 ∷ from-to 2 2 ∷ []
fresh-falls = refl

never-falls : (after between-rounds (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) a-b-a ≡ (from-to 1 3 , 0) ∷ (from-to 1 3 , 0) ∷ (from-to 1 2 , 0) ∷ (from-to 2 2 , 0) ∷ (from-to 2 2 , 1) ∷ [])
            × (after every-solve (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) a-b-a ≡ (from-to 1 3 , 0) ∷ (from-to 2 3 , 0) ∷ (from-to 2 2 , 0) ∷ (from-to 2 2 , 1) ∷ (from-to 2 2 , 2) ∷ [])
never-falls = refl , refl

------------------------------------------------------------------------
-- 2. A question that is free, and nothing is given. The pair with the empty block comes first in
-- the round, and is passed over at once. The client waits with the next pair. CA30R's `spend`
-- stops in front of the free one.

with-empty : Family (Block 2) 3
with-empty = three x-true none h-true

a b c : Var 3
a = inr (inr (inl tt))
b = inr (inl tt)
c = inl tt

next-question : {xs : Family (Block j) n} {ns : Family Nat n} {ask : Ledger n → Question n → Bool} {period : Maybe Nat} → Client.Client joint tuples xs ns ask period → List (Question n)
next-question (Client.done _ _)                 = []
next-question (Client.waiting _ _ _ q _ _ _ _) = q ∷ []

free-at-zero : (questions (each tuples with-empty) first (fresh (each tuples with-empty)) ≡ pair c b ∷ pair c a ∷ [])
             × ((open-question (each tuples with-empty) (fresh (each tuples with-empty)) (pair c b) ≡ false)
             × ((next-question (Of.opened with-empty between-rounds) ≡ pair c a ∷ [])
             × (next-question (fst (Of.resume with-empty between-rounds 0 (Of.opened with-empty between-rounds))) ≡ pair c a ∷ [])))
free-at-zero = refl , refl , refl , refl

-- The single numbers are known before anything is given, and don't count.
singles-apart : (after between-rounds (0 ∷ 1 ∷ []) with-empty ≡ (from-to 2 4 , 0) ∷ (from-to 2 4 , 0) ∷ (from-to 3 3 , 0) ∷ []) × (by-table with-empty ≡ 3)
singles-apart = refl , refl

------------------------------------------------------------------------
-- 3. All 2,197 triples of CA28P's thirteen blocks: 4 solves at once, and one by one with the
-- limits seen in between, which never get wider, with both kinds of checkpoints.

wider : Limits → Limits → Nat
wider (from-to l h) (from-to l′ h′) = (l - l′) + (h′ - h)

widened : List (Limits × Nat) → Nat
widened []                               = 0
widened ((k , _) ∷ [])                   = 0
widened ((k , _) ∷ ks@((k′ , _) ∷ _)) = wider k k′ + widened ks

all-small : total (λ a → total (λ b → total (λ c → widened (after between-rounds (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) (three a b c)) + widened (after every-solve (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) (three a b c))) small) small) small ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 4. Wrong on purpose

-- A checkpoint wherever a part ends. Then it matters how the solves are divided: two parts of one
-- tell more than one part of two.
module AtTheEnds (as : Family (Block j) n) where
  open Of as between-rounds
  open Solve joint tuples as (each tuples as) using (narrower)

  ends : List Nat → Account → Limits → Limits
  ends []       w k = k
  ends (a ∷ as) w k = seen-at (add a w)
    where
    seen-at : Account → Limits
    seen-at w′ = ends as w′ (narrower k (now (fst w′)))

ends-fail : (AtTheEnds.ends a-b-a (1 ∷ 1 ∷ []) (Of.start a-b-a between-rounds) (from-to 1 3) ≡ from-to 2 2)
          × (AtTheEnds.ends a-b-a (2 ∷ []) (Of.start a-b-a between-rounds) (from-to 1 3) ≡ from-to 1 2)
ends-fail = refl , refl

-- What is known at the moment, without the best limits so far: it falls, like the fresh runs.
moment : List Nat → List Limits
moment parts = along parts start
  where
  open Of a-b-a between-rounds
  along : List Nat → Account → List Limits
  along []       (c , _)       = now c ∷ []
  along (a ∷ as) w@(c , _) = now c ∷ along as (add a w)

moment-falls : moment (1 ∷ 1 ∷ 1 ∷ []) ≡ from-to 1 3 ∷ from-to 2 3 ∷ from-to 1 2 ∷ from-to 2 2 ∷ []
moment-falls = refl

-- Each of three blocks says that one of three bits is 1. The solved triple has 1 tuple, and the
-- pairs have 2, so CA30R's test alone would ask for it again. `unasked` doesn't, in any order.
again-asked : let ns = each tuples (three (one a) (one b) (one c))
                  t  = triple-solved (pair-solved (pair-solved (pair-solved (fresh ns) a b 2) a c 2) b c 2) a b c 1
              in (open-question ns t (triple a b c) ≡ true) × ((unasked ns t (triple a b c) ≡ false) × (unasked ns t (triple c a b) ≡ false))
again-asked = refl , refl , refl
