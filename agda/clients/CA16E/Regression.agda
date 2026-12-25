{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: the small regression test. Each form is asked once, for t = 0, b = 2 and c = 1.
-- `Mistaken.enough` says why these values. A form that the generator has read as another term
-- gets the verdict `other-term`, or `other-answers` if this one question shows it as well.
-- Nothing here is a claim yet: a faulty copy of the generator is asked the same (agda/ca16e/faults.sh).
module CA16E.Regression where

open import Kics.Base
open import Kics.Runtime using (Supply)
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Meaning.Demand using (Exp; nat; _⊗_)
open import CA13F.Spec using (Three)
open import CA13F.Requests using (account)
open import CA16E.Tests

-- What the generator made of a form, beside the term written by hand
record Case : Set where
  constructor case
  field
    meant   : Exp Three (nat ⊗ nat)
    read    : Exp Three (nat ⊗ nat)
    program : Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
open Case

data Verdict : Set where
  right other-term other-answers : Verdict

private
  -- The two enumerate the same derivations, but not always in the same order. So lists are
  -- compared sorted.
  insert : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  insert p [] = p ∷ []
  insert (k , l) ((m , n) ∷ ps) with (k <? m) || ((k =? m) && (l <? n))
    where
    infix 5 _<?_
    _<?_ : Nat → Nat → Bool
    _     <? zero  = false
    zero  <? suc n = true
    suc m <? suc n = m <? n
  ... | true  = (k , l) ∷ (m , n) ∷ ps
  ... | false = (m , n) ∷ insert (k , l) ps

  sort : List (Nat × Nat) → List (Nat × Nat)
  sort []       = []
  sort (p ∷ ps) = insert p (sort ps)

-- The verdict on the term that was read, by the source meaning
judged : Values → Case → Verdict
judged (k , m , n) c with same-code (code (read c)) (code (meant c)) | same-answers (sort (answers (read c) k m n)) (sort (answers (meant c) k m n))
... | true  | _     = right
... | false | true  = other-term
... | false | false = other-answers

-- Does the generated program return what is meant, each answer as often, and end by itself?
-- Four choices are enough for every form at these values.
returns : Values → Case → Bool
returns (k , m , n) c with account (program c) k m n 4
... | ps , ended = same-answers (sort ps) (sort (answers (meant c) k m n)) && ended

verdicts : Values → List Case → List Verdict
verdicts v []       = []
verdicts v (c ∷ cs) = judged v c ∷ verdicts v cs

runs : Values → List Case → List Bool
runs v []       = []
runs v (c ∷ cs) = returns v c ∷ runs v cs
