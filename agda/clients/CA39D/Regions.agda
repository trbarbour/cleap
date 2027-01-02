{-# OPTIONS --safe --cubical-compatible #-}

-- Private specialisation of CA37R.Parts to the tagged CA37G walk.
module CA39D.Regions where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose ; smaller)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA32D.Many using (Choice)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions ; as-family ; plus)
open import CA37R.Parts using (left-by ; sum-of)
open import CA39D.Store using (module For)
open import CA39D.Direct using (module Direct)

private variable
  j n : Nat

module Regional (xs : Family (Block j) n) (es : List (For.Entry xs)) where
  open Direct xs es using (State ; low ; high ; paid ; begin ; initial ; turn)
  data Part : Set where
    shut  : Limits → Part              -- nothing to solve
    going : State → Part

  limits-of : Part → Limits
  limits-of (shut k)  = k
  limits-of (going S) = from-to (low S) (high S)

  paid-for : Part → Nat
  paid-for (shut _)  = 0
  paid-for (going S) = paid S

  together : List Part → Limits
  together []       = from-to 0 0
  together (p ∷ ps) = plus (limits-of p) (together ps)

  paid-in-all : List Part → Nat
  paid-in-all []       = 0
  paid-in-all (p ∷ ps) = paid-for p + paid-in-all ps

  ------------------------------------------------------------------------
  open-part : List (Var n) → Limits → Part
  open-part g k = choose (meets k) (shut k) (going (begin (lowest k) (highest k) (initial g)))

  opened : (w before : Limits) → List (List (Var n) × Limits) → List Part
  opened w b []             = []
  opened w b ((g , k) ∷ gs) = open-part g (left-by w (plus b (sum-of xs gs)) k) ∷ opened w (plus b k) gs

  ------------------------------------------------------------------------
  record Count : Set where
    constructor count
    field
      whole : Limits                     -- the best ones so far
      parts : List Part
  open Count public

  seen : Limits → List Part → Count
  seen w ps = count (narrower w (together ps)) ps

  begun : ({m : Nat} → Choice m) → Family Nat n → Ledger n → Limits → Count
  begun which ns t w = seen w (opened w (from-to 0 0) (each-region which ns t (regions t)))

  -- One region after the other. What one leaves of the budget is for the next.
  mutual
    pay : Nat → List Part → List Part
    pay b []             = []
    pay b (shut k ∷ ps)  = shut k ∷ pay b ps
    pay b (going S ∷ ps) = went-on b (paid S) (turn b S) ps

    went-on : (b before : Nat) → State → List Part → List Part
    went-on b p S ps = going S ∷ pay (b - (paid S - p)) ps

  direct : Nat → Count → Count
  direct b c = choose (meets (whole c)) c (seen (whole c) (pay b (parts c)))
