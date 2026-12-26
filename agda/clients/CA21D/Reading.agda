{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21D, reading a stored number from outside. It comes as character codes, and may
-- be longer than any real one. The reader gets a limit on the digits, looks at no more
-- than one character past it (`looks-no-further`), and says `too-long` without making the
-- number. That is a cost of its own, apart from the transitions of the search.
module CA21D.Reading where

open import Kics.Base
open import Kics.Bag using (cong)
open import Agda.Builtin.Nat using (_*_; _-_; _<_)
open import CA11F.Machine using (length)

data Read : Set where
  number     : Nat → Read
  too-long   : Read
  no-number  : Read

-- 48 to 57 are the codes of 0 to 9.
digit : Nat → Maybe Nat
digit code = by ((47 < code) && (code < 58))
  where
  by : Bool → Maybe Nat
  by true  = just (code - 48)
  by false = nothing

digits : (limit so-far : Nat) → List Nat → Read
digit-then : (limit so-far : Nat) → Maybe Nat → List Nat → Read
digits limit       n []       = number n
digits zero        n (c ∷ cs) = too-long
digits (suc limit) n (c ∷ cs) = digit-then limit n (digit c) cs
digit-then limit n nothing  cs = no-number
digit-then limit n (just d) cs = digits limit (n * 10 + d) cs

read : (limit : Nat) → List Nat → Read
read limit []       = no-number
read limit (c ∷ cs) = digits limit 0 (c ∷ cs)

private
  same-digits : (limit n : Nat) (cs ds es : List Nat) → length cs ≡ suc limit → digits limit n (cs ++ ds) ≡ digits limit n (cs ++ es)
  same-then   : (limit n : Nat) (d : Maybe Nat) (cs ds es : List Nat) → length cs ≡ suc limit → digit-then limit n d (cs ++ ds) ≡ digit-then limit n d (cs ++ es)
  same-digits zero        n (c ∷ cs) ds es e = refl
  same-digits (suc limit) n (c ∷ cs) ds es e = same-then limit n (digit c) cs ds es (cong (λ m → m - 1) e)
  same-then limit n nothing  cs ds es e = refl
  same-then limit n (just d) cs ds es e = same-digits limit (n * 10 + d) cs ds es e

-- What follows after one character past the limit makes no difference.
looks-no-further : (limit : Nat) (cs ds es : List Nat) → length cs ≡ suc limit → read limit (cs ++ ds) ≡ read limit (cs ++ es)
looks-no-further limit (c ∷ cs) ds es e = same-digits limit 0 (c ∷ cs) ds es e
