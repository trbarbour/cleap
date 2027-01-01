{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, what computes, first part: direct counting, region by region. It starts from a ledger and safe limits that a count has left behind.
--
-- The ledger parts the members into regions (CA36D). Two of them share no tuple, so nothing is solved between two regions. A region whose limits
-- meet is shut and costs nothing. For each other one CA37G's count is begun, with a budget that all regions share.
--   A region begins with the limits that its ledger gives it, and with what the limits of the whole union leave for it. So one that is alone gets
-- all that is known. The best limits of the whole are kept beside the regions, and nothing is paid once they meet.
module CA37R.Parts where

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
open import CA37G.Packed using (State ; low ; high ; paid ; started ; turn)

private variable
  j n : Nat

data Part (j : Nat) : Set where
  shut  : Limits → Part j              -- nothing to solve
  going : State {j} → Part j

limits-of : Part j → Limits
limits-of (shut k)  = k
limits-of (going S) = from-to (low S) (high S)

paid-for : Part j → Nat
paid-for (shut _)  = 0
paid-for (going S) = paid S

together : List (Part j) → Limits
together []       = from-to 0 0
together (p ∷ ps) = plus (limits-of p) (together ps)

paid-in-all : List (Part j) → Nat
paid-in-all []       = 0
paid-in-all (p ∷ ps) = paid-for p + paid-in-all ps

------------------------------------------------------------------------
-- 1. The beginning

-- What one region can have, if the union has `w` and the others have `o`
left-by : (w o own : Limits) → Limits
left-by w o k = from-to (larger (lowest k) (lowest w - highest o)) (smaller (highest k) (highest w - lowest o))

module _ (as : Family (Block j) n) where

  blocks-of : (g : List (Var n)) → Family (Block j) (size g)
  blocks-of g = each (at as) (as-family g)

  open-part : List (Var n) → Limits → Part j
  open-part g k = choose (meets k) (shut k) (going (started (lowest k) (highest k) (blocks-of g)))

  sum-of : List (List (Var n) × Limits) → Limits
  sum-of []             = from-to 0 0
  sum-of ((_ , k) ∷ gs) = plus k (sum-of gs)

  -- `before`: the limits of the regions before these
  opened : (w before : Limits) → List (List (Var n) × Limits) → List (Part j)
  opened w b []             = []
  opened w b ((g , k) ∷ gs) = open-part g (left-by w (plus b (sum-of gs)) k) ∷ opened w (plus b k) gs

------------------------------------------------------------------------
-- 2. The count

record Count (j : Nat) : Set where
  constructor count
  field
    whole : Limits                     -- the best ones so far
    parts : List (Part j)
open Count public

seen : Limits → List (Part j) → Count j
seen w ps = count (narrower w (together ps)) ps

begun : ({m : Nat} → Choice m) → Family (Block j) n → Family Nat n → Ledger n → Limits → Count j
begun which as ns t w = seen w (opened as w (from-to 0 0) (each-region which ns t (regions t)))

-- One region after the other. What one leaves of the budget is for the next.
mutual
  pay : Nat → List (Part j) → List (Part j)
  pay b []             = []
  pay b (shut k ∷ ps)  = shut k ∷ pay b ps
  pay b (going S ∷ ps) = went-on b (paid S) (turn b S) ps

  went-on : (b before : Nat) → State {j} → List (Part j) → List (Part j)
  went-on b p S ps = going S ∷ pay (b - (paid S - p)) ps

direct : Nat → Count j → Count j
direct b c = choose (meets (whole c)) c (seen (whole c) (pay b (parts c)))

directs : List Nat → Count j → Count j
directs []       c = c
directs (b ∷ bs) c = directs bs (direct b c)
