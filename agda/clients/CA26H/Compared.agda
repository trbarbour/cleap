{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26H, an account that is wrong on purpose: a page is charged with its quota, and not with
-- the transitions that it made.
module CA26H.Compared where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (_answers-within_)
open import CA21D.Checking using (smaller)
open import CA23D.Limited using (Event; page; work; move-to)
open import Saved.Opening using (Queries)
open import CA26H.Paged

module _ (Q : Queries) where
  open Queries Q

  quota-of : Event → Nat
  quota-of (page (_ answers-within n)) = n
  quota-of (work _)                    = 0
  quota-of (move-to _)                 = 0

  see-by-quota      : {q : Query} → List Event → Paged Q q → List (Line Q)
  see-by-quota-then : {q : Query} → (P : Nat) → Event → List Event → Handled Q q → List (Line Q)
  see-by-quota []       r                  = []
  see-by-quota (e ∷ es) r@(_ with-pages P) = see-by-quota-then P e es (handle Q e r)
  see-by-quota-then P e es (o replaying n adding _ and (r with-pages _)) = (o , (n , smaller (quota-of e) P)) ∷ see-by-quota es (r with-pages (P - quota-of e))
