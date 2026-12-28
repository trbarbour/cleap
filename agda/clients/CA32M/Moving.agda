{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32M, the part that runs: a search whose page was declined goes on at another desk. The desk is
-- CA31M's, as it is. Its last frames have the text of every search that is open. A text and a budget of
-- its own are all that the second desk gets.
--
-- `going-on` is the caller at that desk. It opens the text, replays as many transitions as the desk says
-- are missing, and asks for the pages in turn. If anything else is said than what it needs, it stops. It
-- never asks for the same again, since credit doesn't come back at a desk (CA31M.Right.for-good).
--
-- Whoever has several budgets can try one after another with `attempts`. Each was given by the caller.
-- No budget is made here.
module CA32M.Moving where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (work; page; there; answered)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (open-text; tell)
import CA26Q.Desk as D
open import CA27Q.Shared as S using (its-text)
open import CA29K.Room using (Shows; passed; Line; Caller; done; ask)
open import CA30M.Returning using (When-short)
open import CA31M.Adding using (module Adding)
open import Saved.Header using (as-stored)
open import Saved.Opening using (Queries)

record Budget : Set where
  constructor budget
  field
    credit allowance room input slots commands : Nat

module _ (Q : Queries) where
  open Queries Q

  -- The text in the last frame of a search, among all that a desk said.
  frame-of : Nat → List (Line Q) → Maybe (List Symbol)
  frame-of n []             = nothing
  frame-of n ((o , _) ∷ ls) = by o
    where
    if-same : Bool → List Symbol → Maybe (List Symbol)
    if-same true  t = just t
    if-same false t = frame-of n ls
    by : Shows Q → Maybe (List Symbol)
    by (passed (S.at-the-end m (its-text t))) = if-same (m == n) t
    by _                                      = frame-of n ls

  pages-of : Nat → List Request → Caller Q
  if-paged : Nat → List Request → Shows Q → Caller Q
  pages-of n []       = done
  pages-of n (r ∷ rs) = ask (tell n (page r)) (if-paged n rs)
  if-paged n rs (passed (S.passed (D.told (G.passed (answered _ _ _))))) = pages-of n rs
  if-paged n rs _                                                       = done

  if-there : Nat → List Request → Shows Q → Caller Q
  if-there n rs (passed (S.passed (D.told (G.passed there)))) = pages-of n rs
  if-there n rs _                                             = done

  if-opened : List Request → Shows Q → Caller Q
  if-opened rs (passed (S.passed (D.opened n T))) = ask (tell n (work T)) (if-there n rs)
  if-opened rs _                                  = done

  going-on : (limit : Nat) → Query → Store → List Symbol → List Request → Caller Q
  going-on limit q h text rs = ask (open-text limit as-stored q h text) (if-opened rs)

  -- Was a page sent? Then the text from before it is out of date.
  a-page : List (Line Q) → Bool
  a-page []             = false
  a-page ((o , _) ∷ ls) = by o
    where
    by : Shows Q → Bool
    by (passed (S.passed (D.told (G.passed (answered _ _ _))))) = true
    by (passed (S.out-of-pages _ _))                            = true
    by _                                                        = a-page ls

  module Desks (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
    open Adding Q σ wire notice full

    at-desk : Budget → Caller Q → List (Line Q)
    at-desk (budget C P R I S m) k = all-lines m k (start C P R I S)

    -- One desk after another, until a page was sent. What a desk said is an argument of `and-then`, as it is
    -- used twice. If it were named by `where`, a compiled client would let the desk do its work twice.
    attempts : (Budget → Caller Q) → List Budget → List (List (Line Q))
    and-then : (Budget → Caller Q) → List Budget → List (Line Q) → List (List (Line Q))
    others   : Bool → (Budget → Caller Q) → List Budget → List (List (Line Q))
    attempts k []       = []
    attempts k (b ∷ bs) = and-then k bs (at-desk b (k b))
    and-then k bs lines = lines ∷ others (a-page lines) k bs
    others true  k bs = []
    others false k bs = attempts k bs
