{-# OPTIONS --safe --cubical-compatible --guardedness #-}

-- The compatible core cannot import a univalent module back.
-- refused: InfectiveImport
module CoreImportsCubical where

open import Univalence.Selection
