{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35I, the bundle queries as a client of Saved.Driver. Requests are written as those of
-- Saved.Program, with the three numbers b, t and c for a query. No proof is imported.
module CA35I.Program where

open import Kics.Base
open import Agda.Builtin.String using (String)
open import Saved.Driver using (Client; pair; whole-form; every-line)
open import CA35I.Bundles using (bundle; bundles)

bundle-client : Client
bundle-client = record { queries = bundles ; width = 3 ; fits = λ { (bundle _ _ _) → refl } ; parts = pair }

program : String → String
program = every-line whole-form bundle-client
