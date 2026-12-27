{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30M, a desk that is wrong on purpose: `lending`. After a page that didn't fit it leaves the
-- search to be replayed, but what that replay needs isn't set aside. Other searches can have it, and
-- then more is replayed than the credit.
module CA30M.Compared where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (page)
open import CA25I.Desk using (Command; tell)
import CA26Q.Desk as D
open import CA27Q.Shared as S using (_with-pages_)
open import Saved.Opening using (Queries)
open import CA29K.Room
open import CA30M.Returning

module Wrong (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Returning Q σ wire notice full

  -- What was free before the page is free again.
  lending : Command Q → Desk Q → Served
  lending c@(tell _ (page _)) d@((D.desk C _ _ _ _ with-pages _) with-room _) = by (serve-one c d)
    where
    by : Served → Served
    by (withheld again n new a reading i then ((D.desk _ I S N hs with-pages P) with-room R)) = withheld again n new a reading i then ((D.desk C I S N hs with-pages P) with-room R)
    by t = t
  lending c d = serve-one c d
