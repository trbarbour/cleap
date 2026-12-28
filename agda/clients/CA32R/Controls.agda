{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R, closed cases with numbers written by hand: a table, a ring, the two families that no
-- pair or triple tells apart, a case that this client loses, and a wrong order of the questions.
-- "Zeros" are the pairs that CA32E's test by position proves to be apart.

module CA32R.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; module Solve)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Tight using (Step ; upper-first ; bounds ; asked-in ; one-each)
open import CA32D.Controls using (three-by-three)
open import CA32D.Many using (Choice ; all-earlier ; if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; with-zeros ; all-pairs)
open import CA32R.Combined

private variable
  j n : Nat

between-rounds : Maybe Nat
between-rounds = nothing

-- Any limits and any last source, with so many solves at once: the best limits, and what is left
module Run (as : Family (Block j) n) (zs : Hints n) (solves : Nat) where
  private
    N = each tuples as
    open Clients {Ledger n} Step (unasked N)

  ended : (Ledger n → Limits) → (Ledger n → List (Question n)) → Limits × Nat
  ended read last = by (resume solves (B.opened upper-first (with-zeros zs (fresh N))))
    where
    module B = Between read (asked-in N) last between-rounds
    open B.Given (Solve.solved joint tuples as N)
    by : Client × Nat → Limits × Nat
    by (c , left) = best c , left

  before : Limits × Nat
  before = ended (bounds N) (one-each N)

  now-with : Choice n → Limits × Nat
  now-with which = ended (many-bounds which N) (one-then-many which N)

  -- Wrong on purpose: only the triples of the choice are asked for in the end.
  only-many : Choice n → Limits × Nat
  only-many which = ended (many-bounds which N) (for-many which N)

no-zeros : Hints n
no-zeros = []

zeros-of : Family (Block j) n → Hints n
zeros-of {n = n} as = Zeros.proved by-position as (all-pairs n)

-- CA31R's client without zeros and with them, and the new one with all earlier blocks and with those that gain
four-ways : Family (Block j) n → Nat → (Limits × Nat) × ((Limits × Nat) × ((Limits × Nat) × (Limits × Nat)))
four-ways as solves = Run.before as no-zeros solves , Run.before as (zeros-of as) solves
                    , Run.now-with as (zeros-of as) solves all-earlier , Run.now-with as (zeros-of as) solves if-gaining

------------------------------------------------------------------------
-- 1. A table: three columns and three rows. Nine crossings are solved. CA31R's client solves the six
-- other pairs as well, and doesn't know the number.

table : (by-table three-by-three ≡ 15) × (four-ways three-by-three 20 ≡ ((from-to 15 17 , 5) , (from-to 15 17 , 11) , (from-to 15 15 , 11) , (from-to 15 15 , 11)))
table = refl , refl

------------------------------------------------------------------------
-- 2. A ring: 000 and 001, 001 and 011, 011 and 111, and a block that says that all three bits are
-- equal. Neighbours share one tuple. The closing block has no bit that is fixed, so the test sees
-- only that the first and the third are apart. There the new limit adds nothing.

private
  x y z : Var 3
  x = inl tt
  y = inr (inl tt)
  z = inr (inr (inl tt))

  link : _ → Block 3
  link cs = block 3 (((tt , z) , y) , x) cs

ring : Family (Block 3) 4
ring = (((tt , link (z is false ∷ y is false ∷ [])) , link (z is false ∷ x is true ∷ [])) , link (y is true ∷ x is true ∷ [])) , link (z ≐ y ∷ y ≐ x ∷ [])

around : (by-table ring ≡ 4) × (four-ways ring 10 ≡ ((from-to 4 4 , 4) , (from-to 4 4 , 5) , (from-to 4 4 , 5) , (from-to 4 4 , 5)))
around = refl , refl

------------------------------------------------------------------------
-- 3. The two families with 7 and 8 tuples. They stay at 7 to 8 with everything solved, as they must.

parity : let same = (from-to 7 8 , 1) , (from-to 7 8 , 1) , (from-to 7 8 , 1) , (from-to 7 8 , 1) in (four-ways even-sum 11 ≡ same) × (four-ways odd-sum 11 ≡ same)
parity = refl , refl

------------------------------------------------------------------------
-- 4. Better and worse

private
  a b c d e : Var 5
  a = inl tt
  b = inr (inl tt)
  c = inr (inr (inl tt))
  d = inr (inr (inr (inl tt)))
  e = inr (inr (inr (inr (inl tt))))

  five : _ → Block 5
  five cs = block 5 (((((tt , e) , d) , c) , b) , a) cs

  p q r s : Var 4
  p = inl tt
  q = inr (inl tt)
  r = inr (inr (inl tt))
  s = inr (inr (inr (inl tt)))

  four : _ → Block 4
  four cs = block 4 ((((tt , s) , r) , q) , p) cs

-- One zero, and three crossings that the limit takes off together: a solve less, and the number is known.
gained : Family (Block 5) 4
gained = (((tt , five (e ≢ d ∷ [])) , five (c is false ∷ [])) , five (b is false ∷ a ≢ e ∷ [])) , five (b ≐ e ∷ c is true ∷ [])

one-solve-less : (by-table gained ≡ 29) × (four-ways gained 10 ≡ ((from-to 29 30 , 2) , (from-to 29 30 , 3) , (from-to 29 29 , 3) , (from-to 29 29 , 3)))
one-solve-less = refl , refl

-- A losing case. CA31R's client gives the tenth solve back. The new one pays it for a triple whose
-- answer could have made the upper limit smaller, and doesn't.
lost : Family (Block 4) 4
lost = (((tt , four (r is false ∷ [])) , four (p is true ∷ [])) , four (q ≢ r ∷ [])) , four (q ≐ p ∷ s ≢ q ∷ [])

one-solve-lost : (by-table lost ≡ 14) × (four-ways lost 10 ≡ ((from-to 14 15 , 1) , (from-to 14 15 , 1) , (from-to 14 15 , 0) , (from-to 14 15 , 0)))
one-solve-lost = refl , refl

-- Taking those that gain can be better than taking all, with the same solves.
chosen : Family (Block 4) 5
chosen = ((((tt , four (q is false ∷ s ≢ r ∷ [])) , four (s is true ∷ p is true ∷ [])) , four (s ≢ p ∷ [])) , four (q ≐ p ∷ s ≢ r ∷ [])) , four (q ≐ p ∷ [])

better-chosen : (by-table chosen ≡ 14) × (four-ways chosen 20 ≡ ((from-to 14 15 , 7) , (from-to 14 15 , 7) , (from-to 14 15 , 7) , (from-to 14 14 , 7)))
better-chosen = refl , refl

------------------------------------------------------------------------
-- 5. Wrong on purpose: the triples for many earlier blocks first. After 31 solves this is behind CA31R's client.

in-order : Family (Block 4) 6
in-order = (((((tt , four (p is false ∷ [])) , four (s is true ∷ q is false ∷ [])) , four (p ≐ r ∷ [])) , four (r is true ∷ q ≢ r ∷ [])) , four (q ≢ p ∷ s is true ∷ [])) , four (s ≐ r ∷ [])

falls-behind : (Run.before in-order no-zeros 31 ≡ (from-to 14 15 , 0)) × ((Run.now-with in-order (zeros-of in-order) 31 if-gaining ≡ (from-to 14 15 , 0)) × (Run.only-many in-order (zeros-of in-order) 31 if-gaining ≡ (from-to 14 16 , 0)))
falls-behind = refl , refl , refl
