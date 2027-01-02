{-# OPTIONS --safe --cubical-compatible #-}

module CA39N.Read where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import CA22B.Text using (Symbol)
open Symbol

-- Consume the first two delimiters. Leave the large final field in place.
Field = List Symbol × List Char
Request = List Symbol × (List Symbol × List Symbol)

more : Symbol → Maybe Field → Maybe Field
more s nothing = nothing
more s (just (ss , rest)) = just ((s ∷ ss) , rest)

front : List Char → Maybe Field
front (' ' ∷ cs) = just ([] , cs)
front ('0' ∷ cs) = more d0 (front cs)
front ('1' ∷ cs) = more d1 (front cs)
front ('2' ∷ cs) = more d2 (front cs)
front ('3' ∷ cs) = more d3 (front cs)
front ('4' ∷ cs) = more d4 (front cs)
front ('5' ∷ cs) = more d5 (front cs)
front ('6' ∷ cs) = more d6 (front cs)
front ('7' ∷ cs) = more d7 (front cs)
front ('8' ∷ cs) = more d8 (front cs)
front ('9' ∷ cs) = more d9 (front cs)
front ('.' ∷ cs) = more end (front cs)
front _ = nothing

add : Symbol → Maybe (List Symbol) → Maybe (List Symbol)
add s nothing = nothing
add s (just ss) = just (s ∷ ss)

payload : List Char → Maybe (List Symbol)
payload [] = just []
payload ('0' ∷ cs) = add d0 (payload cs)
payload ('1' ∷ cs) = add d1 (payload cs)
payload ('2' ∷ cs) = add d2 (payload cs)
payload ('3' ∷ cs) = add d3 (payload cs)
payload ('4' ∷ cs) = add d4 (payload cs)
payload ('5' ∷ cs) = add d5 (payload cs)
payload ('6' ∷ cs) = add d6 (payload cs)
payload ('7' ∷ cs) = add d7 (payload cs)
payload ('8' ∷ cs) = add d8 (payload cs)
payload ('9' ∷ cs) = add d9 (payload cs)
payload ('.' ∷ cs) = add end (payload cs)
payload _ = nothing

parse : List Char → Maybe Request
parse cs with front cs
... | nothing = nothing
... | just (k , rs) with front rs
...   | nothing = nothing
...   | just (r , ts) with payload ts
...     | nothing = nothing
...     | just t = just (k , r , t)

prefix : List Symbol → List Char → List Char
prefix [] cs = cs
prefix (d0 ∷ ss) cs = '0' ∷ prefix ss cs
prefix (d1 ∷ ss) cs = '1' ∷ prefix ss cs
prefix (d2 ∷ ss) cs = '2' ∷ prefix ss cs
prefix (d3 ∷ ss) cs = '3' ∷ prefix ss cs
prefix (d4 ∷ ss) cs = '4' ∷ prefix ss cs
prefix (d5 ∷ ss) cs = '5' ∷ prefix ss cs
prefix (d6 ∷ ss) cs = '6' ∷ prefix ss cs
prefix (d7 ∷ ss) cs = '7' ∷ prefix ss cs
prefix (d8 ∷ ss) cs = '8' ∷ prefix ss cs
prefix (d9 ∷ ss) cs = '9' ∷ prefix ss cs
prefix (end ∷ ss) cs = '.' ∷ prefix ss cs

frame : List Symbol → List Symbol → List Symbol → List Char
frame k r t = prefix k (' ' ∷ prefix r (' ' ∷ prefix t []))
