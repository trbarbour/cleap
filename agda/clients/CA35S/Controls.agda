{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, closed cases with numbers written by hand. Two families of five blocks on three bits, which the compiled comparison found, both with 8
-- rows together. In the first one the client ends at 7 to 8, and one probe gives the number. In the second one four blocks share too
-- much, and it takes two probes to know that. Then CA35D's triangle and a block that is there four times, where the client's
-- limits meet first. Each question is written as the places of its members, the oldest member as 0.
module CA35S.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; Ledger ; fresh)
open import CA30R.Spend using (Question ; triple)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33D.Controls using (planes ; known-with)
open import CA33F.Tail using (known ; ledger)
open import CA34K.Controls using (each-members)
open import CA35K.Controls using (p₀ ; p₁ ; p₃ ; p₅)
open import CA35D.Controls using (triangle ; four-times)
open import CA35D.Triples using (Four ; four ; Verdict ; verdict ; number-is ; uncovered ; lacking)
open import CA35S.Client
open import CA35S.Probes using (Look ; told ; probe)
open import CA35S.Triples using (Place ; fours ; look-for)

private variable
  j n : Nat

data Says : Set where
  the-number : Nat → Says
  four-named : List Nat → Says
  it-lacks   : Says

private
  place-of : Var n → Nat
  place-of {suc zero}    _       = 0
  place-of {suc (suc n)} (inl _) = suc n
  place-of {suc (suc n)} (inr x) = place-of x

  in-words : Verdict n → Says
  in-words (number-is u)                = the-number u
  in-words (uncovered (four m k j i) _) = four-named (place-of i ∷ place-of j ∷ place-of k ∷ place-of m ∷ [])
  in-words (lacking _ _)                = it-lacks

record Seen : Set where
  constructor seen
  field
    own with-verdict : Limits
    probes left      : Nat
    says             : Says

module With (as : Family (Block j) n) where
  open Closing if-gaining 0 joint tuples as (each tuples as) upper-first between-rounds public

  ends : (budget : Nat) (parts : List Nat) → State × Nat
  ends b parts = spend-all parts (opening no-zeros b , 0)

  view : State × Nat → Seen
  view (s , left) = seen (best (client s)) (limits s) (probed s) left (in-words (verdict (each tuples as) (ledger (ledger-of (client s)))))

  after : (budget : Nat) (parts : List Nat) → Seen
  after b parts = view (ends b parts)

  solved : (budget : Nat) (parts : List Nat) → List (List Nat)       -- the latest first
  solved b parts = each-members (paid (fst (ends b parts)))

private
  x y z : Var 3
  x = inr (inr (inl tt))
  y = inr (inl tt)
  z = inl tt

  three-bits : List (Atom 3) → Block 3
  three-bits cs = block 3 (((tt , x) , y) , z) cs

-- x is 0; x is 1; y is 0; z is 0; and x and y are the same but x and z differ
one-short : Family (Block 3) 5
one-short = ((((tt , three-bits (x is false ∷ [])) , three-bits (x is true ∷ [])) , three-bits (y is false ∷ [])) , three-bits (z is false ∷ [])) , three-bits (x ≐ y ∷ x ≢ z ∷ [])

-- x is 0; y is 0; x and z are the same; x and z differ; x is 0 and y and z are the same
too-close : Family (Block 3) 5
too-close = ((((tt , three-bits (x is false ∷ [])) , three-bits (y is false ∷ [])) , three-bits (x ≐ z ∷ [])) , three-bits (x ≢ z ∷ [])) , three-bits (x is false ∷ y ≐ z ∷ [])

module O = With one-short
module C = With too-close
module T = With triangle
module F = With four-times

------------------------------------------------------------------------
-- 1. One probe, if there is a budget for it

both-are-eight : (by-table one-short ≡ 8) × (by-table too-close ≡ 8)
both-are-eight = refl , refl

-- The client alone is done after 16 solves. Without a budget nothing else happens, and the limits are its own.
without-a-budget : O.after 0 (30 ∷ []) ≡ seen (from-to 7 8) (from-to 7 8) 0 14 it-lacks
without-a-budget = refl

-- The probe asks for the places 1, 2 and 4. More budget than that isn't used.
one-probe : O.after 1 (30 ∷ []) ≡ seen (from-to 7 8) (from-to 8 8) 1 13 (the-number 8)
one-probe = refl

not-more : (O.after 9 (30 ∷ []) ≡ O.after 1 (30 ∷ [])) × (O.solved 9 (30 ∷ []) ≡ (1 ∷ 2 ∷ 4 ∷ []) ∷ O.solved 0 (30 ∷ []))
not-more = refl , refl

-- The credit ends just before the probe, and just after it.
to-the-solve : (O.after 9 (16 ∷ []) ≡ seen (from-to 7 8) (from-to 7 8) 0 0 it-lacks) × (O.after 9 (17 ∷ []) ≡ seen (from-to 7 8) (from-to 8 8) 1 0 (the-number 8))
to-the-solve = refl , refl

in-parts : (O.after 9 (5 ∷ 0 ∷ 11 ∷ 1 ∷ 13 ∷ []) ≡ O.after 9 (30 ∷ [])) × (O.solved 9 (5 ∷ 0 ∷ 11 ∷ 1 ∷ 13 ∷ []) ≡ O.solved 9 (30 ∷ []))
in-parts = refl , refl

------------------------------------------------------------------------
-- 2. Four blocks that share too much. After one probe nothing can be said. After the second one the four are named, all but place 3, and no
-- further solve is paid. The sixteen that are left stay left, though six triples have no answer.

after-probes : (C.after 1 (30 ∷ []) ≡ seen (from-to 7 8) (from-to 7 8) 1 17 it-lacks) × (C.after 9 (30 ∷ []) ≡ seen (from-to 7 8) (from-to 7 8) 2 16 (four-named (4 ∷ 2 ∷ 1 ∷ 0 ∷ [])))
after-probes = refl , refl

the-two : C.solved 9 (30 ∷ []) ≡ (1 ∷ 2 ∷ 4 ∷ []) ∷ (1 ∷ 3 ∷ 4 ∷ []) ∷ C.solved 0 (30 ∷ [])
the-two = refl

------------------------------------------------------------------------
-- 3. The client's limits meet first. For the triangle the test would need ten answers, and has three. In the other family four blocks share all,
-- so the test could never give a number. Nobody asks it.

client-is-enough : (T.after 9 (30 ∷ []) ≡ seen (from-to 4 4) (from-to 4 4) 0 27 it-lacks) × (F.after 9 (30 ∷ []) ≡ seen (from-to 2 2) (from-to 2 2) 0 27 it-lacks)
client-is-enough = refl , refl

------------------------------------------------------------------------
-- 4. A zero that is known. The test stands at a group of four planes, two of them parallel. If that is known, the group is passed and the first
-- triple for the sum is asked. If not, the group's own first triple is.

-- What is asked at this place, and the place after it
next-at : (as : Family (Block j) n) → Place n → Ledger n → List Nat × Place n
next-at {n = n} as p t = by (look-for (each tuples as) (known t 0 0) p)
  where
  by : Look _ (Place n) _ (known t 0 0) → List Nat × Place n
  by (told _)      = [] , p
  by (probe q _ r) = next (each-members (q ∷ [])) , r
    where
    next : List (List Nat) → List Nat
    next []      = []
    next (m ∷ _) = m

private
  the-sum : List (Question 6)
  the-sum = triple p₅ p₃ p₀ ∷ []

at-the-group : Ledger 6 → List Nat × Place 6
at-the-group = next-at planes (fours (four p₀ p₃ p₅ p₁ ∷ []) the-sum)

known-zero : at-the-group (known-with planes []) ≡ ((0 ∷ 3 ∷ 5 ∷ []) , fours [] [])
known-zero = refl

-- The place stays at the group until all is known of it.
not-known : at-the-group (fresh (each tuples planes)) ≡ ((1 ∷ 3 ∷ 5 ∷ []) , fours (four p₀ p₃ p₅ p₁ ∷ []) the-sum)
not-known = refl

-- Three triples of a group are answered, and none is empty. Then the fourth one is asked, before all pairs.
private
  oldest second third newest : Var 4
  newest = inl tt
  third  = inr (inl tt)
  second = inr (inr (inl tt))
  oldest = inr (inr (inr (inl tt)))

  three : List (Question 4)
  three = triple oldest second third ∷ triple oldest second newest ∷ triple oldest third newest ∷ []

  the-only-group : Place 4
  the-only-group = fours (four newest third second oldest ∷ []) []

the-fourth : next-at four-times the-only-group (known-with four-times three) ≡ ((1 ∷ 2 ∷ 3 ∷ []) , the-only-group)
the-fourth = refl
