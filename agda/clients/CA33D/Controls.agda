{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D, closed cases with numbers written by hand: planes in three directions, what is said
-- of a ledger that isn't complete and of wrong classes, and why four members in one tuple matter.
module CA33D.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; _is_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family ; module Sums)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA32D.Controls using (four-bits)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; with-zeros ; all-pairs)
open import CA32E.Right using (answered-with)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33D.Classes
open import CA33D.Fourth using (module AllTriples)

private variable
  j n : Nat

------------------------------------------------------------------------
-- The ledger with a zero for each pair that is apart by position, and with these answers

known-with : Family (Block j) n → List (Question n) → Ledger n
known-with as qs = answered-with joint tuples as (each tuples as) qs (with-zeros (Zeros.proved by-position as (all-pairs _)) (fresh (each tuples as)))

said : Family Class n → Family (Block j) n → List (Question n) → Verdict n
said cs as qs = verdict cs (each tuples as) (known-with as qs)

number-of : Verdict n → Maybe Nat
number-of (number-is u)  = just u
number-of (together _ _) = nothing
number-of (lacking _ _)  = nothing

needed : Family Class n → List (Question n)
needed cs = needed-pairs (with-classes cs) ++ needed-triples (with-classes cs)

------------------------------------------------------------------------
-- 1. 4 by 4 by 4 points. Three planes in the first direction, two in the second and one in the third
-- leave 1 · 2 · 3 points out.

private
  -- Six names for bits, and six for the planes
  a b c d e f : Var 6
  f = inl tt
  e = inr (inl tt)
  d = inr (inr (inl tt))
  c = inr (inr (inr (inl tt)))
  b = inr (inr (inr (inr (inl tt))))
  a = inr (inr (inr (inr (inr (inl tt)))))

  -- Two of the bits are fixed.
  plane : Var 6 → Bool → Var 6 → Bool → Block 6
  plane v p w q = block 6 ((((((tt , a) , b) , c) , d) , e) , f) (v is p ∷ w is q ∷ [])

planes : Family (Block 6) 6
planes = (((((tt , plane a false b false) , plane a false b true) , plane a true b false) , plane c false d false) , plane c false d true) , plane e false f false

directions : Family Class 6
directions = (((((tt , first) , first) , first) , second) , second) , third

-- 11 pairs with 4 points each, and 6 triples with one: 96 + 6 - 44
the-number : (by-table planes ≡ 58) × (number-of (said directions planes (needed directions)) ≡ just 58)
the-number = refl , refl

how-many-needed : let long = λ (qs : List (Question 6)) → size qs in (long (needed-pairs (with-classes directions)) ≡ 11) × (long (needed-triples (with-classes directions)) ≡ 6)
how-many-needed = refl , refl

------------------------------------------------------------------------
-- 2. A ledger that isn't complete: the verdict names what it lacks, and nothing else.

but-one : List (Question n) → List (Question n)
but-one []       = []
but-one (q ∷ qs) = qs

last-triple : said directions planes (needed-pairs (with-classes directions) ++ but-one (needed-triples (with-classes directions))) ≡ lacking (triple c e f) []
last-triple = refl

nothing-solved : said directions planes [] ≡ lacking (pair e f) (but-one (needed directions))
nothing-solved = refl

-- The limits before are left as they are.
still-safe : (closed-by (said directions planes []) (from-to 16 80) ≡ from-to 16 80) × (closed-by (said directions planes (needed directions)) (from-to 16 80) ≡ from-to 58 58)
still-safe = refl , refl

------------------------------------------------------------------------
-- 3. Wrong classes: the last plane crosses the two of the second direction. Everything is solved, and
-- the verdict is no number.

wrong-directions : Family Class 6
wrong-directions = (((((tt , first) , first) , first) , second) , second) , second

crossing : said wrong-directions planes (needed directions) ≡ together (e , f) ((d , f) ∷ [])
crossing = refl

-- Members that share nothing may be in different classes. Then the pair is known from its zero.
finer : Family Class 5
finer = ((((tt , first) , first) , second) , third) , third

five-planes : number-of (said finer (fst planes) (needed finer)) ≡ just 56
five-planes = refl

------------------------------------------------------------------------
-- 4. A tuple in four members. Each of four blocks says that one of four bits is 1. There are three
-- classes, so two of the four are in one, and are found.

two-and-two : Family Class 4
two-and-two = (((tt , first) , second) , third) , third

in-one-class : said two-and-two four-bits (needed two-and-two) ≡ together (inr (inl tt) , inl tt) []
in-one-class = refl

module _ {j n : Nat} (as : Family (Block j) n) where
  open Sums {Block j} joint tuples using (singles ; pairs)
  open AllTriples {Block j} joint tuples using (triples)

  -- The number without the check
  unchecked : Nat
  unchecked = (singles as + triples as) - pairs as

-- It is 16. But only 15 of the 16 tuples have a 1.
one-too-many : (by-table four-bits ≡ 15) × (unchecked four-bits ≡ 16)
one-too-many = refl , refl

------------------------------------------------------------------------
-- 5. CA31D's two families. All pairs and triples have the same numbers, and the unions have 7 and 8.
-- So no test that reads a ledger can tell for which of them the number is right.

only-one-right : ((by-table even-sum ≡ 7) × (unchecked even-sum ≡ 8)) × ((by-table odd-sum ≡ 8) × (unchecked odd-sum ≡ 8))
only-one-right = (refl , refl) , (refl , refl)

-- So the number can be right without such classes. The second family has none: each two of its blocks
-- share something. All pairs and triples are solved here, and every choice of classes is refused.
private
  for-all : (Class → Bool) → Bool
  for-all p = p first && (p second && p third)

  refuses : Verdict n → Bool
  refuses (together _ _) = true
  refuses _              = false

  no-choice : Family (Block j) 4 → Bool
  no-choice as = for-all λ c → for-all λ e → for-all λ g → for-all λ h → refuses (said (((((tt , c) , e) , g) , h)) as (six-pairs ++ four-triples))

no-classes : (no-choice even-sum ≡ true) × (no-choice odd-sum ≡ true)
no-classes = refl , refl
