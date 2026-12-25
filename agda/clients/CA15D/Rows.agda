{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15D, the specification: what a program with private Boolean unknowns returns,
-- said by total rows, before there is any symbolic answer. It uses CA13H's language, its
-- enumerator of all rows, and the value of a form. It uses no store and no update.
module CA15D.Rows where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language
open import CA13H.Store using (Form; val)
open import CA13H.Brute using (every; brute; both-bits; sift; passes; passes-all)

-- What is returned: k visible bits. Each one is a bit, or an unknown, perhaps negated.
Row : Nat → Nat → Set
Row n zero    = ⊤
Row n (suc k) = Row n k × Form n

-- Read with ONE valuation for all components.
read : (n k : Nat) → Row n k → Val n → Val k
read n zero    r       ω = tt
read n (suc k) (r , f) ω = read n k r ω , val n ω f

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- A program: private unknowns, constraints on them, and what it returns.
record Program (k : Nat) : Set where
  constructor program
  field
    unknowns : Nat
    holds    : Problem unknowns
    returns  : Row unknowns k
open Program public

rows : {k : Nat} → Program k → List (Val k)
rows {k} (program n cs r) = map (read n k r) (brute n cs)

-- A program that is given j bits, and has private unknowns of its own. The bits given are
-- the oldest unknowns, so what it returns can mention them. It can't mention the private
-- unknowns of whoever gives them: they have no name here.
record Next (j k : Nat) : Set where
  constructor next
  field
    fresh    : Nat
    holds′   : Problem (fresh + j)
    returns′ : Row (fresh + j) k
open Next public

-- All rows for the fresh unknowns, above the bits given.
above : (m : Nat) {j : Nat} → Val j → List (Val (m + j))
above zero    v = v ∷ []
above (suc m) v = each (above m v) both-bits

rows-given : {j k : Nat} → Next j k → Val j → List (Val k)
rows-given {j} {k} (next m cs r) v = map (read (m + j) k r) (sift (passes-all (m + j) cs) (above m v))

-- First one program and then the next, on each of its rows; and a caller that keeps the
-- rows which satisfy a constraint on the visible bits.
rows-then : {j k : Nat} → Program j → Next j k → List (Val k)
rows-then P N = each (rows P) (rows-given N)

only : {k : Nat} → Atom k → List (Val k) → List (Val k)
only {k} c = sift (passes k c)
