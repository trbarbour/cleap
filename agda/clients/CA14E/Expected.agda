{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14E, part 4. What the guards should mean, WRITTEN BY HAND from their text. This
-- module imports the source language and no generator, registry or example.
--
--     less zero = failure                 minus m zero    = m
--     less (suc n) = n                    minus m (suc n) = less (minus m n)
--     whenZero zero    b = b
--     whenZero (suc _) b = failure
--
--     matched       x (pair a b) = whenZero (minus x a) b
--     matchedSecond x (pair a b) = whenZero (minus x b) a
--     twiceFirst    x (pair a b) = whenZero (minus a a) x
--     twiceBack     x (pair a b) = whenZero (minus a a) a
--     second        x (pair a b) = b
--     keep          x (pair a b) = x
module CA14E.Expected where

open import Kics.Base
open import Meaning.Demand

------------------------------------------------------------------------
-- 1. Terms. `here` is the newest binder.

less : Exp (∅ ▸ nat) nat
less = rec (var here) failᵉ (var (there here))

minus : Exp (∅ ▸ nat ▸ nat) nat
minus = rec (var here) (var (there here)) (call less (ε ▹ var here))

whenZero : Exp (∅ ▸ nat ▸ nat) nat
whenZero = rec (var (there here)) (var here) failᵉ

-- Beneath one binder. The scope of an arm is: outer, first field, second field.
Arm : Set
Arm = Exp (∅ ▸ nat ▸ nat ▸ nat) nat

outer first-field second-field : Exp (∅ ▸ nat ▸ nat ▸ nat) nat
outer        = var (there (there here))
first-field  = var (there here)
second-field = var here

matched matchedSecond twiceFirst twiceBack second keep : Arm
matched       = call whenZero (ε ▹ call minus (ε ▹ outer ▹ first-field) ▹ second-field)
matchedSecond = call whenZero (ε ▹ call minus (ε ▹ outer ▹ second-field) ▹ first-field)
twiceFirst    = call whenZero (ε ▹ call minus (ε ▹ first-field ▹ first-field) ▹ outer)
twiceBack     = call whenZero (ε ▹ call minus (ε ▹ first-field ▹ first-field) ▹ first-field)
second        = second-field
keep          = outer

-- Beneath two binders, the match being about the outermost: `there` once more, and the
-- fields stay where they are.
matched-beneath-two : Exp (∅ ▸ nat ▸ nat ▸ nat ▸ nat) nat
matched-beneath-two = call whenZero (ε ▹ call minus (ε ▹ var (there (there (there here))) ▹ var (there here)) ▹ var here)

-- Wrong arms for `matched`. The outer variable keeps the index that it had outside the
-- match, or is shifted for one field only.
unshifted shifted-once : Arm
unshifted    = call whenZero (ε ▹ call minus (ε ▹ var here ▹ first-field) ▹ second-field)
shifted-once = call whenZero (ε ▹ call minus (ε ▹ var (there here) ▹ first-field) ▹ second-field)

------------------------------------------------------------------------
-- 2. Meaning, for plain numbers: the answers for one `x`, one `a` and one `b`

if-equal : Nat → Nat → Nat → List Nat
if-equal zero    zero    r = r ∷ []
if-equal zero    (suc _) r = []
if-equal (suc _) zero    r = []
if-equal (suc m) (suc n) r = if-equal m n r

Meaning₃ : Set
Meaning₃ = Nat → Nat → Nat → List Nat

matchedᴹ matchedSecondᴹ twiceFirstᴹ twiceBackᴹ secondᴹ keepᴹ : Meaning₃
matchedᴹ       x a b = if-equal x a b
matchedSecondᴹ x a b = if-equal x b a
twiceFirstᴹ    x a b = x ∷ []
twiceBackᴹ     x a b = a ∷ []
secondᴹ        x a b = b ∷ []
keepᴹ          x a b = x ∷ []

-- Which draws an arm looks at. One that it doesn't look at isn't enumerated.
record Looks : Set where
  constructor looks
  field
    at-outer at-first at-second : Bool

-- The three ways of filling the pair, for an outer coin `x`:
--   apart     pair (fresh coin) (fresh coin)
--   with-x    pair x (fresh coin)
--   doubled   pair d d, where `d` is one more coin, drawn after `x`
over : Bool → (Nat → List Nat) → List Nat
over false f = f 0
over true  f = f 0 ++ f 1

infixr 5 _or_
_or_ : Bool → Bool → Bool
true  or _ = true
false or c = c

apart with-x doubled : Looks → Meaning₃ → List Nat
apart   (looks x a b) m = over x λ i → over a λ j → over b λ k → m i j k
with-x  (looks x a b) m = over (x or a) λ i → over b λ k → m i i k
doubled (looks x a b) m = over x λ i → over (a or b) λ j → m i j j

-- How often each of 0 and 1 is an answer, and how many others there are.
Tally : Set
Tally = Nat × (Nat × Nat)

tally : List Nat → Tally
tally []             = 0 , 0 , 0
tally (0 ∷ vs)       = let a , b , c = tally vs in suc a , b , c
tally (1 ∷ vs)       = let a , b , c = tally vs in a , suc b , c
tally (_ ∷ vs)       = let a , b , c = tally vs in a , b , suc c
