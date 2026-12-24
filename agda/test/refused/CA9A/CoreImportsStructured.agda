{-# OPTIONS --safe --cubical-compatible #-}

-- The core's proofs can't come to depend on the comparison through the Structure Identity Principle.
-- expect: InfectiveImport
module CA9A.CoreImportsStructured where

open import CA9A.Labels          -- accepted
open import CA9A.Structured
