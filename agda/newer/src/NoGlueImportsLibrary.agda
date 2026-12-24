{-# OPTIONS --safe --cubical=no-glue --guardedness #-}

-- The Cubical library is built in full mode, so none of it is available here, and
-- no theorem about `ua` can be stated.
-- expect: InfectiveImport
module NoGlueImportsLibrary where

open import Cubical.Foundations.Prelude
