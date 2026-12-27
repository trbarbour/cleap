{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25I, a desk that is wrong on purpose: each opening gets the credit anew. This is
-- what a service does that keeps the credit with the opening (one CA23D client for each text).
module CA25I.Compared where

open import Kics.Base
open import Saved.Opening using (Queries)
open import CA25I.Desk

module _ (Q : Queries) (C : Nat) where

  anew : Command Q → Desk Q → Desk Q
  anew (open-text _ _ _ _ _) (desk _ I hs) = desk C I hs
  anew _                     d             = d

  serve-anew : Caller Q → Desk Q → List (Line Q)
  serve-anew-then : (Seen Q → Caller Q) → Served Q → List (Line Q)
  serve-anew done      d = []
  serve-anew (ask c k) d = serve-anew-then k (serve-one Q c (anew c d))
  serve-anew-then k (seen o replaying n reading m leaving d) = (o , (n , m)) ∷ serve-anew (k o) d
