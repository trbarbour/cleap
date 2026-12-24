{-# OPTIONS --safe --cubical-compatible #-}

-- What the compiled clients of step CA7 share: reading their input and printing
-- their answer. An input is a route, `s` (straight) or `x` (crossed), then sides,
-- as in `sLRRL`. The conversions aren't here: each client gets them from the
-- interface that it tests.
module Reading where

open import Kics.Base
open import Interface.Choice
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String

data Route : Set where
  by-straight by-crossed : Route

readSides : List Char → Maybe (List Side)
readSides []          = just []
readSides ('\n' ∷ []) = just []
readSides ('L' ∷ cs) with readSides cs
... | just ss = just (left ∷ ss)
... | nothing = nothing
readSides ('R' ∷ cs) with readSides cs
... | just ss = just (right ∷ ss)
... | nothing = nothing
readSides (_ ∷ cs)    = nothing

read : List Char → Maybe (Route × List Side)
read ('s' ∷ cs) with readSides cs
... | just ss = just (by-straight , ss)
... | nothing = nothing
read ('x' ∷ cs) with readSides cs
... | just ss = just (by-crossed , ss)
... | nothing = nothing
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

showCodes : List Code → String
showCodes []       = "\n"
showCodes (c ∷ cs) = primStringAppend (showCode c) (showCodes cs)

run : (Route → List Side → List Code) → String → String
run convert input with read (primStringToList input)
... | nothing       = " not an input\n"
... | just (r , ss) = showCodes (convert r ss)
