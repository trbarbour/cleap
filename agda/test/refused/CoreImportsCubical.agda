{-# OPTIONS --safe --cubical-compatible --guardedness #-}

-- The compatible core cannot import a univalent module back.
-- expect: InfectiveImport
module CoreImportsCubical where

open import Univalence.Selection
