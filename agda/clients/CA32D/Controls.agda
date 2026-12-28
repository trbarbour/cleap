{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D, closed cases with numbers written by hand, families that this limit still doesn't
-- decide, and wrong ways to use the discounts.
module CA32D.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (x-true ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan using (Plan ; in-order ; parts)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; left ; module Solve)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31D.Two using (two-limits ; discount ; near ; possible) renaming (module Blocks to Before)
open import CA32D.Many

private variable
  j m n : Nat

------------------------------------------------------------------------
-- 1. A fixed plan and a ledger

-- The order given, without a forest
as-given : (m k : Nat) → Plan m k
as-given m zero    = tt
as-given m (suc k) = (oldest k , nothing) , as-given (suc m) k
  where
  oldest : (k : Nat) → Var (suc k)
  oldest zero    = inl tt
  oldest (suc k) = inr (oldest k)

every-pair every-triple : Family (Var n) m → List (Question n)
every-pair {m = zero}  _        = []
every-pair {m = suc m} (ps , x) = with-x ps
  where
  with-x : {m : Nat} → Family _ m → List (Question _)
  with-x {zero}  _        = every-pair ps
  with-x {suc m} (as , a) = pair a x ∷ with-x as
every-triple {m = zero}  _        = []
every-triple {m = suc m} (ps , x) = with-x ps
  where
  with-x : {m : Nat} → Family _ m → List (Question _)
  with-x {zero}  _        = every-triple ps
  with-x {suc m} (as , b) = with-both as
    where
    with-both : {m : Nat} → Family _ m → List (Question _)
    with-both {zero}  _        = with-x as
    with-both {suc m} (bs , a) = triple a b x ∷ with-both bs

module _ (as : Family (Block j) n) where
  private
    N = each tuples as

  answered : List (Question n) → Ledger n → Ledger n
  answered []       t = t
  answered (q ∷ qs) t = answered qs (Solve.solved joint tuples as N t q)

  pairs-known all-known : Ledger n
  pairs-known = answered (every-pair (everyone n)) (fresh N)
  all-known   = answered (every-triple (everyone n)) pairs-known

  -- CA31D's upper limit for the order given, and the two of this step
  uppers : Ledger n → Nat × (Nat × Nat)
  uppers t = highest (two-limits N t P) , (upper-with all-earlier N t P , upper-with if-gaining N t P)
    where P = as-given 0 n

  -- Wrong: both discounts are taken off, one after the other.
  added : Ledger n → Nat
  added t = parts N - both (in-order (as-given 0 n) (everyone n))
    where
    both : {m : Nat} → Family (Var n) m → Nat
    both {zero}  _        = 0
    both {suc m} (ps , x) = both ps + (discount t ps x + gain (possible t) (near t ps x))

  -- Wrong: low numbers of the triples are taken off, and not high ones.
  with-certain : Ledger n → Nat
  with-certain t = parts N - all (in-order (as-given 0 n) (everyone n))
    where
    all : {m : Nat} → Family (Var n) m → Nat
    all {zero}  _        = 0
    all {suc m} (ps , x) = all ps + larger (discount t ps x) (gain (sure all-earlier N t x) (near t ps x))

------------------------------------------------------------------------
-- 2. By hand, with all pairs and triples solved

private
  infixl 4 _،_
  _،_ : {X : Set} → Family X n → X → Family X (suc n)
  xs ، x = xs , x

-- Four times the same image. The sum for the last one is 3 + 3 + ... less as much, so 0. The old
-- choice stays: one earlier block holds it all.
four-same : Family (Block 2) 4
four-same = tt ، x-true ، x-true ، x-true ، x-true

same-images : (by-table four-same ≡ 2) × ((uppers four-same (all-known four-same) ≡ (2 , (2 , 2))) × (gain (possible (all-known four-same)) (near (all-known four-same) (((tt , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt)) (inl tt)) ≡ 0))
same-images = refl , (refl , refl)

-- A table with four rows and four columns. The names count a row and a column, by two bits each.
private
  line : Bool → Bool → Var 4 → Var 4 → Block 4
  line p q x y = block 4 ((((tt , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt)) , inl tt) (x is p ∷ y is q ∷ [])

row column : Bool → Bool → Block 4
row    p q = line p q (inr (inr (inr (inl tt)))) (inr (inr (inl tt)))
column p q = line p q (inr (inl tt)) (inl tt)

-- Three columns, and then a row that crosses each of them
three-crossed : Family (Block 4) 4
three-crossed = tt ، column false false ، column false true ، column true false ، row false false

crossed : (by-table three-crossed ≡ 13) × (uppers three-crossed (pairs-known three-crossed) ≡ (14 , (13 , 13)))
crossed = refl , refl

-- Three columns and three rows. No plan lets CA31D take off all nine crossings.
three-by-three : Family (Block 4) 6
three-by-three = tt ، column false false ، column false true ، column true false ، row false false ، row false true ، row true false

nine-crossings : (by-table three-by-three ≡ 15) × ((Before.tighter 35 three-by-three ≡ from-to 15 17) × (uppers three-by-three (pairs-known three-by-three) ≡ (18 , (15 , 15))))
nine-crossings = refl , (refl , refl)

------------------------------------------------------------------------
-- 3. A triple that isn't solved. The last block is "a is 0". Each of the others has one tuple of
-- it, always a different one, and the tuple 1 0 0, which isn't in it.

private
  a b c : Var 3
  a = inr (inr (inl tt))
  b = inr (inl tt)
  c = inl tt

  says : List (Atom 3) → Block 3
  says ds = block 3 (((tt , a) , b) , c) ds

outside : Family (Block 3) 4
outside = tt ، says (b is false ∷ c is false ∷ []) ، says (b is false ∷ (a ≢ c) ∷ []) ، says (c is false ∷ (a ≢ b) ∷ []) ، says (a is false ∷ [])

-- With pairs only, all three might share the same tuple with it.
unsolved : (by-table outside ≡ 5) × ((uppers outside (pairs-known outside) ≡ (7 , (7 , 7))) × (uppers outside (all-known outside) ≡ (6 , (5 , 5))))
unsolved = refl , (refl , refl)

-- One of the three triples is missing.
one-missing : let t = answered outside (triple (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inl tt) ∷ triple (inr (inr (inr (inl tt)))) (inr (inl tt)) (inl tt) ∷ []) (pairs-known outside) in uppers outside t ≡ (6 , (6 , 6))
one-missing = refl

-- The program solves such a triple itself, after CA31D's way, if there is a solve left for it.
solved-after : Family (Block 4) 4
solved-after = tt ، four (x is false ∷ []) ، four (y ≐ z ∷ w ≐ x ∷ []) ، four (y is true ∷ []) ، four (w is true ∷ (y ≢ x) ∷ [])
  where
  w x y z : Var 4
  w = inr (inr (inr (inl tt)))
  x = inr (inr (inl tt))
  y = inr (inl tt)
  z = inl tt
  four : List (Atom 4) → Block 4
  four = block 4 ((((tt , w) , x) , y) , z)

one-solve-more : (by-table solved-after ≡ 14) × ((Before.tighter 10 solved-after ≡ from-to 14 15) × ((Blocks.with-everyone 9 solved-after ≡ from-to 14 15) × (Blocks.with-everyone 10 solved-after ≡ from-to 14 14)))
one-solve-more = refl , (refl , (refl , refl))

------------------------------------------------------------------------
-- 4. Which earlier blocks are taken makes a difference. The first column is there three times. All
-- five sum to 5 - 3, so to no more than two do. Those that gain are the three different ones.

repeated : Family (Block 4) 6
repeated = tt ، column false false ، column false false ، column false false ، column false true ، column true false ، row false false

chosen : (by-table repeated ≡ 13) × (uppers repeated (all-known repeated) ≡ (14 , (14 , 13)))
chosen = refl , refl

-- Of four bits, each block says that one is 1. So one tuple is in all four, and the limit is one
-- above the number, also for CA31D. With three such blocks it would be exact.
four-bits : Family (Block 4) 4
four-bits = tt ، says-one (inr (inr (inr (inl tt)))) ، says-one (inr (inr (inl tt))) ، says-one (inr (inl tt)) ، says-one (inl tt)
  where
  says-one : Var 4 → Block 4
  says-one x = block 4 ((((tt , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt)) , inl tt) (x is true ∷ [])

in-all-four : (by-table four-bits ≡ 15) × (uppers four-bits (all-known four-bits) ≡ (16 , (16 , 16)))
in-all-four = refl , refl

------------------------------------------------------------------------
-- 5. What pairs and triples don't tell, this limit doesn't tell either: CA31D's two families

undecided : ((by-table even-sum ≡ 7) × (Blocks.with-everyone 10 even-sum ≡ from-to 7 8)) × ((by-table odd-sum ≡ 8) × (Blocks.with-everyone 10 odd-sum ≡ from-to 7 8))
undecided = (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- 6. Wrong on purpose

added-fails : (added outside (all-known outside) ≡ 1) × (by-table outside ≡ 5)
added-fails = refl , refl

certain-fails : (with-certain four-bits (pairs-known four-bits) ≡ 8) × (by-table four-bits ≡ 15)
certain-fails = refl , refl
