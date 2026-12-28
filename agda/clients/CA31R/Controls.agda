{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R, closed cases with numbers written by hand, two families that no solve of a pair or a
-- triple can tell apart, and wrong ways to go on.

module CA31R.Controls where

open import Kics.Base
open import Kics.Bag using (sym)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA18H.Lists using (total)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; x-true ; h-true ; unlike ; by-table)
open import CA29D.Forest using (Family ; at)
open import CA29D.OfBlocks using (union-of)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
import CA31D.Two as D
open import CA31D.Controls using (bits ; even-sum ; odd-sum)
import CA31E.Controls as E
open import CA31E.Resume using (unasked)
open import CA31R.Client using (module Clients)
open import CA31R.Right using (module OfBlocks)
open import CA31R.Tight

private variable
  j n : Nat

between-rounds every-solve : Maybe Nat
between-rounds = nothing
every-solve    = just 0

module Of (as : Family (Block j) n) (steps : List Step) (period : Maybe Nat) where
  open Tight joint tuples as (each tuples as) steps period public

-- Before and after each part: the best limits, and what is left
after : List Step → Maybe Nat → List Nat → Family (Block j) n → List (Limits × Nat)
after steps period parts as = along parts (start , 0)
  where
  open Of as steps period
  along : List Nat → Account → List (Limits × Nat)
  along []       (c , left) = (best c , left) ∷ []
  along (a ∷ as) (c , left) = (best c , left) ∷ along as (add a (c , left))

at-the-end : List Step → Maybe Nat → List Nat → Family (Block j) n → Limits × Nat
at-the-end steps period parts as = by (add-all parts (start , 0))
  where
  open Of as steps period
  by : Account → Limits × Nat
  by (c , left) = best c , left

------------------------------------------------------------------------
-- 1. By hand

-- Each two of three blocks share one tuple, and no tuple is in all three. CA31E's client never
-- knows the upper limit. This one does after four solves, and takes no fifth one.
triangle : (E.after E.between-rounds (3 ∷ 1 ∷ 1 ∷ []) (three x-true h-true unlike) ≡ (from-to 2 6 , 0) ∷ (from-to 3 4 , 0) ∷ (from-to 3 4 , 0) ∷ (from-to 3 4 , 1) ∷ [])
         × (after three-first between-rounds (3 ∷ 1 ∷ 1 ∷ []) (three x-true h-true unlike) ≡ (from-to 2 6 , 0) ∷ (from-to 3 4 , 0) ∷ (from-to 3 3 , 0) ∷ (from-to 3 3 , 1) ∷ [])
triangle = refl , refl

three-bits : after three-first between-rounds (4 ∷ []) bits ≡ (from-to 4 12 , 0) ∷ (from-to 7 7 , 0) ∷ []
three-bits = refl

------------------------------------------------------------------------
-- 2. A new plan with a worse limit. Four blocks over five bits. CA31D from the start again has
-- the limits 14 and 15 after five solves, and 14 and 16 after six. The client keeps the 15.

private
  p q r s t : Var 5
  p = inl tt
  q = inr (inl tt)
  r = inr (inr (inl tt))
  s = inr (inr (inr (inl tt)))
  t = inr (inr (inr (inr (inl tt))))

  says : _ → Block 5
  says cs = block 5 (((((tt , t) , s) , r) , q) , p) cs

replanned : Family (Block 5) 4
replanned = (((tt , says (q is true ∷ s ≐ q ∷ [])) , says (t is true ∷ t ≢ p ∷ [])) , says (r ≢ p ∷ s ≐ q ∷ p ≢ t ∷ [])) , says (p ≐ q ∷ q is true ∷ s is true ∷ [])

fresh-widens : (D.Blocks.tighter 5 replanned ≡ from-to 14 15) × (D.Blocks.tighter 6 replanned ≡ from-to 14 16)
fresh-widens = refl , refl

never-widens : after three-first every-solve (5 ∷ 1 ∷ 1 ∷ []) replanned ≡ (from-to 8 24 , 0) ∷ (from-to 14 15 , 0) ∷ (from-to 14 15 , 0) ∷ (from-to 15 15 , 0) ∷ []
never-widens = refl

-- Wrong on purpose: what is known at the moment, without the best limits so far.
moment-widens : let open Of replanned three-first between-rounds
                    seen-at = λ a → bounds (each tuples replanned) (ledger-of (fst (resume a start))) in (seen-at 5 ≡ from-to 14 15) × (seen-at 6 ≡ from-to 14 16)
moment-widens = refl , refl

------------------------------------------------------------------------
-- 3. All 2,197 triples of CA28P's thirteen blocks, with one solve after the other: how much the
-- limits get wider at any point, how far the number is outside, and how far the upper limit is
-- above it in the end. For three blocks four solves are enough for that.

private
  apart : Limits → Nat → Nat
  apart (from-to l h) u = (l - u) + (u - h)

  wrong-in : Nat → List (Limits × Nat) → Nat
  wrong-in u []                              = 0
  wrong-in u ((k , _) ∷ [])                  = apart k u + (highest k - u)
  wrong-in u ((k , _) ∷ ks@((k′ , _) ∷ _)) = apart k u + (E.wider k k′ + wrong-in u ks)

all-small : total (λ a → total (λ b → total (λ c → wrong-in (by-table (three a b c)) (after three-first between-rounds (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) (three a b c))) small) small) small ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 4. What pairs and triples can't decide. CA31D's two families of four blocks show 7 and 8
-- tuples. First that every question has the same answer in both, also with a name twice.

private
  _and_ : Bool → Bool → Bool
  true  and c = c
  false and c = false

  both : (b c : Bool) → (b and c) ≡ true → (b ≡ true) × (c ≡ true)
  both true  true  _ = refl , refl
  both true  false ()
  both false c     ()

  equal : Nat → Nat → Bool
  equal zero    zero    = true
  equal zero    (suc _) = false
  equal (suc _) zero    = false
  equal (suc m) (suc n) = equal m n

  equal-is : (m n : Nat) → equal m n ≡ true → m ≡ n
  equal-is zero    zero    _ = refl
  equal-is zero    (suc _) ()
  equal-is (suc _) zero    ()
  equal-is (suc m) (suc n) e = more (equal-is m n e)
    where
    more : m ≡ n → suc m ≡ suc n
    more refl = refl

  for-all : (n : Nat) → (Var n → Bool) → Bool
  for-all zero    f = true
  for-all (suc n) f = f (inl tt) and for-all n (λ i → f (inr i))

  each-one : (n : Nat) (f : Var n → Bool) → for-all n f ≡ true → (i : Var n) → f i ≡ true
  each-one zero    f e ()
  each-one (suc n) f e (inl _) = fst (both (f (inl tt)) (for-all n (λ i → f (inr i))) e)
  each-one (suc n) f e (inr i) = each-one n (λ i → f (inr i)) (snd (both (f (inl tt)) (for-all n (λ i → f (inr i))) e)) i

  answer : Family (Block 3) 4 → Question 4 → Nat
  answer = OfBlocks.answer

  alike : Question 4 → Bool
  alike q = equal (answer even-sum q) (answer odd-sum q)

  pairs-alike : for-all 4 (λ a → for-all 4 (λ b → alike (pair a b))) ≡ true
  pairs-alike = refl

  triples-alike : for-all 4 (λ a → for-all 4 (λ b → for-all 4 (λ c → alike (triple a b c)))) ≡ true
  triples-alike = refl

same-answers : (q : Question 4) → answer even-sum q ≡ answer odd-sum q
same-answers q = equal-is (answer even-sum q) (answer odd-sum q) (by q)
  where
  by : (q : Question 4) → alike q ≡ true
  by (pair a b)     = each-one 4 (λ b → alike (pair a b)) (each-one 4 (λ a → for-all 4 (λ b → alike (pair a b))) pairs-alike a) b
  by (triple a b c) = each-one 4 (λ c → alike (triple a b c)) (each-one 4 (λ b → for-all 4 (λ c → alike (triple a b c)))
    (each-one 4 (λ a → for-all 4 (λ b → for-all 4 (λ c → alike (triple a b c)))) triples-alike a) b) c

private
  evens = union-of even-sum
  odds  = union-of odd-sum

two-numbers : (size (fst evens) ≡ 7) × (size (fst odds) ≡ 8)
two-numbers = refl , refl

-- So whatever the rounds, the checkpoints and the parts are, both numbers stay within the limits,
-- and these never meet. This is for every number of solves, not only for those tried here.
always-open : (steps : List Step) (period : Maybe Nat) (parts : List Nat) →
              let k = Blocks.after-parts steps period parts even-sum in ((lowest k ≤ 7) × (8 ≤ highest k)) × (Blocks.after-parts steps period parts odd-sum ≡ k)
always-open steps period parts = (fst (fst inside) , snd (snd inside)) , sym (OfBlocks.same-limits even-sum odd-sum refl same-answers steps period parts)
  where
  inside = OfBlocks.both-inside even-sum odd-sum refl same-answers steps period (fst evens) (fst odds) (snd evens) (snd odds) parts

never-decided : (steps : List Step) (period : Maybe Nat) (parts : List Nat) →
                let k = Blocks.after-parts steps period parts even-sum in highest k ≤ lowest k → ⊥
never-decided steps period parts = OfBlocks.never-decided even-sum odd-sum refl same-answers steps period (fst evens) (fst odds) (snd evens) (snd odds) parts λ ()

-- All six pairs and four triples are solved in the end, and an eleventh solve is given back. With
-- the round for the upper limit first, the best limits come one solve earlier.
one-by-one : (after three-first between-rounds (6 ∷ 2 ∷ 1 ∷ 1 ∷ 1 ∷ []) even-sum
                ≡ (from-to 4 16 , 0) ∷ (from-to 6 10 , 0) ∷ (from-to 6 10 , 0) ∷ (from-to 7 8 , 0) ∷ (from-to 7 8 , 0) ∷ (from-to 7 8 , 1) ∷ [])
           × (after upper-first between-rounds (6 ∷ 2 ∷ 1 ∷ 1 ∷ 1 ∷ []) even-sum
                ≡ (from-to 4 16 , 0) ∷ (from-to 6 10 , 0) ∷ (from-to 7 8 , 0) ∷ (from-to 7 8 , 0) ∷ (from-to 7 8 , 0) ∷ (from-to 7 8 , 1) ∷ [])
one-by-one = refl , refl

-- The round for the upper limit has the best triple of each block that has one, and so has the last
-- source. So several questions wait together. Of five bits, each block says that one is 1. All pairs are
-- solved, and in the second case also CA30R's six triples.
queue : {ns : Family Nat n} → Clients.Client Step (unasked ns) → List (Question n)
queue (Clients.done _ _)                  = []
queue (Clients.waiting _ _ _ q qs _ _ _) = q ∷ qs

five-bits : Family (Block 5) 5
five-bits = ((((tt , says (t is true ∷ [])) , says (s is true ∷ [])) , says (r is true ∷ [])) , says (q is true ∷ [])) , says (p is true ∷ [])

one-for-each : (queue (fst (Of.resume five-bits upper-first between-rounds 10 (Of.start five-bits upper-first between-rounds)))
                  ≡ triple p q r ∷ triple q r s ∷ triple r s t ∷ [])
             × (queue (fst (Of.resume five-bits three-first between-rounds 16 (Of.start five-bits three-first between-rounds)))
                  ≡ triple q r s ∷ triple r s t ∷ [])
one-for-each = refl , refl

-- A triple that can't make the upper limit smaller isn't solved. Nine questions are answered, and
-- the tenth solve is given back, though the limits don't meet.
one-too-many : Family (Block 5) 4
one-too-many = (((tt , says (r ≢ t ∷ t ≢ s ∷ [])) , says (r is true ∷ [])) , says (s is true ∷ r ≢ p ∷ [])) , says (p ≢ q ∷ [])

gives-back : at-the-end three-first between-rounds (10 ∷ []) one-too-many ≡ (from-to 27 28 , 1)
gives-back = refl

-- One number more tells them apart: the tuples in all four blocks.
in-all-four : Family (Block 3) 4 → Nat
in-all-four ((((_ , a) , b) , c) , d) = tuples (joint (joint (joint a b) c) d)

four-tell : (in-all-four even-sum ≡ 1) × (in-all-four odd-sum ≡ 0)
four-tell = refl , refl
