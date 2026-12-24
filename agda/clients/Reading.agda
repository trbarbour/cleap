{-# OPTIONS --safe --cubical-compatible #-}

-- What the compiled clients of step CA7 share: reading their input and printing
-- their answer. An input is a route, `s` (straight) or `x` (crossed), then sides,
-- as in `sLRRL`. Step CA8 adds the way back: `S` or `X`, then codes, as in `S0110`.
-- So the input chooses which of two equivalences runs, and in which direction. The
-- conversions aren't here: each client gets them from the interface that it tests.
module Reading where

open import Kics.Base
open import Kics.Runtime using (mapMaybe)
open import Interface.Choice
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String

data Route : Set where
  by-straight by-crossed : Route

letters : {A : Set} → (Char → Maybe A) → List Char → Maybe (List A)
letters f []          = just []
letters f ('\n' ∷ []) = just []
letters f (c ∷ cs) with f c | letters f cs
... | just a | just as = just (a ∷ as)
... | _      | _       = nothing

side : Char → Maybe Side
side 'L' = just left
side 'R' = just right
side _   = nothing

code : Char → Maybe Code
code '0' = just c0
code '1' = just c1
code _   = nothing

data Input : Set where
  sides-in : Route → List Side → Input
  codes-in : Route → List Code → Input

read : List Char → Maybe Input
read ('s' ∷ cs) = mapMaybe (sides-in by-straight) (letters side cs)
read ('x' ∷ cs) = mapMaybe (sides-in by-crossed) (letters side cs)
read ('S' ∷ cs) = mapMaybe (codes-in by-straight) (letters code cs)
read ('X' ∷ cs) = mapMaybe (codes-in by-crossed) (letters code cs)
read _ = nothing

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- A code, and the branch that it picks.
showCode : Code → String
showCode c = primStringAppend (name c) (pickCode c ":left" ":right")
  where
  name : Code → String
  name c0 = " c0"
  name c1 = " c1"

-- A side, and the branch that it picks, by its own definition.
showSide : Side → String
showSide s = primStringAppend (name s) (pickSide s ":left" ":right")
  where
  name : Side → String
  name left  = " L"
  name right = " R"

showAll : {A : Set} → (A → String) → List A → String
showAll f []       = "\n"
showAll f (a ∷ as) = primStringAppend (f a) (showAll f as)

run : (Route → List Side → List Code) → (Route → List Code → List Side) → String → String
run there back input with read (primStringToList input)
... | nothing             = " not an input\n"
... | just (sides-in r ss) = showAll showCode (there r ss)
... | just (codes-in r cs) = showAll showSide (back r cs)
