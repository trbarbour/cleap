{-# OPTIONS --safe --cubical-compatible #-}

-- Support proof. Compare conversion before applying the common strict continuation.
module CA39N.Boundary where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import CA22B.Text using (Symbol)
open Symbol
open import Kics.Bag using (cong ; sym ; trans)
open import CA32I.Program using (parts ; text ; texts)
open import CA39N.Read
open import CA39N.Right
open import CA39N.Program

-- Add characters to the first word of an already separated suffix.
extend : (ss : List Symbol) (cs w : List Char) (ws : List (List Char)) →
         parts cs ≡ w ∷ ws → parts (prefix ss cs) ≡ prefix ss w ∷ ws
extend [] cs w ws h = h
extend (d0 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d1 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d2 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d3 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d4 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d5 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d6 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d7 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d8 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (d9 ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl
extend (end ∷ ss) cs w ws h rewrite extend ss cs w ws h = refl

word : (ss : List Symbol) → text (prefix ss []) ≡ just ss
word [] = refl
word (d0 ∷ ss) rewrite word ss = refl
word (d1 ∷ ss) rewrite word ss = refl
word (d2 ∷ ss) rewrite word ss = refl
word (d3 ∷ ss) rewrite word ss = refl
word (d4 ∷ ss) rewrite word ss = refl
word (d5 ∷ ss) rewrite word ss = refl
word (d6 ∷ ss) rewrite word ss = refl
word (d7 ∷ ss) rewrite word ss = refl
word (d8 ∷ ss) rewrite word ss = refl
word (d9 ∷ ss) rewrite word ss = refl
word (end ∷ ss) rewrite word ss = refl

split : (k r t : List Symbol) →
        parts (frame k r t) ≡ prefix k [] ∷ prefix r [] ∷ prefix t [] ∷ []
split k r t = extend k (' ' ∷ prefix r (' ' ∷ prefix t [])) [] (prefix r [] ∷ prefix t [] ∷ []) h
  where
  rest : parts (prefix r (' ' ∷ prefix t [])) ≡ prefix r [] ∷ prefix t [] ∷ []
  rest = extend r (' ' ∷ prefix t []) [] (prefix t [] ∷ []) goal
    where
    goal : parts (' ' ∷ prefix t []) ≡ [] ∷ prefix t [] ∷ []
    goal rewrite extend t [] [] [] refl = refl
  h : parts (' ' ∷ prefix r (' ' ∷ prefix t [])) ≡ [] ∷ prefix r [] ∷ prefix t [] ∷ []
  h rewrite rest = refl

-- The original fH branch accepts precisely three converted fields.
three : Maybe (List (List Symbol)) → Maybe Request
three (just (k ∷ r ∷ t ∷ [])) = just (k , r , t)
three _ = nothing

before : List Char → Maybe Request
before cs = three (texts (parts cs))

converted : (k r t : List Symbol) →
            three (texts (prefix k [] ∷ prefix r [] ∷ prefix t [] ∷ [])) ≡ just (k , r , t)
converted k r t rewrite word k | word r | word t = refl

same-input : (k r t : List Symbol) → parse (frame k r t) ≡ before (frame k r t)
same-input k r t = trans (parse-right k r t)
  (sym (trans (cong (λ xs → three (texts xs)) (split k r t)) (converted k r t)))

-- Apply the identical strict continuation, including request decoding,
-- from-place, strictly-faster indexed and judged.
same-reply : (k r t : List Symbol) →
             answer false (parse (frame k r t)) ≡ answer false (before (frame k r t))
same-reply k r t = cong (answer false) (same-input k r t)
