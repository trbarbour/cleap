{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35R, what computes: CA35D's test, and for the four blocks that it stops at CA35E's certificates. CA35D stops at
-- four blocks of which each three share something. But all four may still share nothing. A cycle of contradicting
-- conditions shows it, and then they needn't stop the test. The certificate for a family is a list: four blocks, and the places of
-- the conditions of a cycle in their joint block. It is made once. The test only checks it, against the blocks that it is given.
module CA35R.Quadruples where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (Ledger)
open import CA33D.Classes using (is-zero ; read ; all-singles)
open import CA35D.Triples public using (Four ; four ; Verdict ; number-is ; uncovered ; lacking ; pairs-in ; triples-in ; all-groups ; uncovered-in ; decided ; closed-by)
open import CA35E.Cycle using (Certificate ; empty ; shows ; decide ; refutes ; same-var) renaming (Verdict to Decision)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. The test, with a function that leaves out some of the four that are named

verdict-with : (List (Four n) → List (Four n)) → Family Nat n → Ledger n → Verdict n
verdict-with left ns t = from (all-groups t)
  where
  from : _ → Verdict _
  from g = decided (all-singles ns) (left (uncovered-in ns t g)) (read ns t (pairs-in g)) (read ns t (triples-in g))

------------------------------------------------------------------------
-- 2. The certificate of a family

Entry : Nat → Set
Entry n = Four n × Certificate

same-four : Four n → Four n → Bool
same-four {n} (four a b c e) (four a′ b′ c′ e′) = choose (same-var n a a′) (choose (same-var n b b′) (choose (same-var n c c′) (same-var n e e′) false) false) false

-- The entry for these four, and what comes after it. So a list in the order of the test is gone through once.
ahead : Four n → List (Entry n) → Maybe (Certificate × List (Entry n))
ahead f []             = nothing
ahead f ((g , c) ∷ es) = choose (same-four f g) (just (c , es)) (ahead f es)

module _ (as : Family (Block j) n) where

  together : Four n → Block j
  together (four a b c e) = joint (joint (joint (at as a) (at as b)) (at as c)) (at as e)

  -- Those without an accepted entry are left.
  unexcused    : List (Entry n) → List (Four n) → List (Four n)
  unexcused-by : Four n → List (Four n) → List (Entry n) → Maybe (Certificate × List (Entry n)) → List (Four n)
  unexcused es []       = []
  unexcused es (f ∷ fs) = unexcused-by f fs es (ahead f es)
  unexcused-by f fs es nothing          = f ∷ unexcused es fs
  unexcused-by f fs es (just (c , ds)) = choose (refutes (together f) c) (unexcused ds fs) (f ∷ unexcused ds fs)

  verdict : List (Entry n) → Family Nat n → Ledger n → Verdict n
  verdict es = verdict-with (unexcused es)

  -- For comparison: each fourfold intersection is solved, and nothing is kept of it.
  not-empty : List (Four n) → List (Four n)
  not-empty []       = []
  not-empty (f ∷ fs) = choose (is-zero (tuples (together f))) (not-empty fs) (f ∷ not-empty fs)

  ----------------------------------------------------------------------
  -- 3. Making it. The first four blocks that share a tuple end the work, since then the formula is wrong.

  data Made : Set where
    certificate : List (Entry n) → Made
    all-four    : Four n → Val j → Made

  with-entry : Entry n → Made → Made
  with-entry e (certificate es) = certificate (e ∷ es)
  with-entry e (all-four f v)   = all-four f v

  make : List (Four n) → Made
  make []       = certificate []
  make (f ∷ fs) = by (decide (together f))
    where
    by : Decision j → Made
    by (empty c) = with-entry (f , c) (make fs)
    by (shows v) = all-four f v

  prepare : Family Nat n → Ledger n → Made
  prepare ns t = make (uncovered-in ns t (all-groups t))
