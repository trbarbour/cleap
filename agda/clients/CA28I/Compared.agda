{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28I, two clients that are wrong on purpose.
module CA28I.Compared where

open import Kics.Base
open import CA23D.Limited using (Event)
import CA26H.Paged as H
open H using (Paged; _with-pages_; _replaying_adding_and_)
open import Saved.Opening using (Queries)
open import CA28I.Veto

module _ (Q : Queries) where
  open Queries Q

  Way : Set
  Way = {q : Query} → Admission Answer → Event → Paged Q q → Handled Q q

  -- A vetoed page is paid back, as if nothing had been done.
  refunding : Way
  refunding {q} admit e r = by (handle Q admit e r)
    where
    repaid : Paged Q q → Paged Q q → Paged Q q
    repaid (_ with-pages P) (r with-pages _) = r with-pages P
    by : Handled Q q → Handled Q q
    by (vetoed again n new m then r′) = vetoed again n new m then repaid r r′
    by s                              = s

  -- The search goes on after a vetoed page, so its answers are lost.
  going-on : Way
  going-on {q} admit e r = by (H.handle Q e r) (handle Q admit e r)
    where
    by : H.Handled Q q → Handled Q q → Handled Q q
    by (_ replaying _ adding _ and r′) (vetoed again n new m then _) = vetoed again n new m then r′
    by _                               s                             = s

  see-by      : Way → {q : Query} → Caller Q → Paged Q q → List (Line Q)
  see-by-then : Way → {q : Query} → (Said Answer → Caller Q) → Handled Q q → List (Line Q)
  see-by f done            r = []
  see-by f (ask e admit k) r = see-by-then f k (f admit e r)
  see-by-then f k (o again n new m then r) = (o , (n , m)) ∷ see-by f (k o) r
