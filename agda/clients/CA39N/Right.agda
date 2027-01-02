{-# OPTIONS --safe --cubical-compatible #-}

module CA39N.Right where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import CA22B.Text using (Symbol)
open Symbol
open import CA39N.Read

front-right : (ss : List Symbol) (cs : List Char) → front (prefix ss (' ' ∷ cs)) ≡ just (ss , cs)
front-right [] cs = refl
front-right (d0 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d1 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d2 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d3 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d4 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d5 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d6 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d7 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d8 ∷ ss) cs rewrite front-right ss cs = refl
front-right (d9 ∷ ss) cs rewrite front-right ss cs = refl
front-right (end ∷ ss) cs rewrite front-right ss cs = refl

payload-right : (ss : List Symbol) → payload (prefix ss []) ≡ just ss
payload-right [] = refl
payload-right (d0 ∷ ss) rewrite payload-right ss = refl
payload-right (d1 ∷ ss) rewrite payload-right ss = refl
payload-right (d2 ∷ ss) rewrite payload-right ss = refl
payload-right (d3 ∷ ss) rewrite payload-right ss = refl
payload-right (d4 ∷ ss) rewrite payload-right ss = refl
payload-right (d5 ∷ ss) rewrite payload-right ss = refl
payload-right (d6 ∷ ss) rewrite payload-right ss = refl
payload-right (d7 ∷ ss) rewrite payload-right ss = refl
payload-right (d8 ∷ ss) rewrite payload-right ss = refl
payload-right (d9 ∷ ss) rewrite payload-right ss = refl
payload-right (end ∷ ss) rewrite payload-right ss = refl

parse-right : (k r t : List Symbol) → parse (frame k r t) ≡ just (k , r , t)
parse-right k r t rewrite front-right k (prefix r (' ' ∷ prefix t []))
                        | front-right r (prefix t [])
                        | payload-right t = refl
