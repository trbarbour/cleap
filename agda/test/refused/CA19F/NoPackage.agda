{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: a user who needs a package can't take one from an offer that has none.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA19F.NoPackage where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Meaning.Demand hiding (join)
open import CA18B.Syntax using (at; up; _⊕_)
open import CA19F.Program
open import CA19F.Package
open import CA19F.Queries
open import CA19F.Controls using (the)

accepted : Package bundleᴱ bundleᴸ
accepted = the bundle-offer tt

wrong : Package areaᴱ areaᴸ
wrong = the area-offer tt
