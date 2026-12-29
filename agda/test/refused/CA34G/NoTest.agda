{-# OPTIONS --safe --cubical-compatible #-}

-- The comparison with every single forest, without the test. For any terms and blocks the test isn't known to say yes.
-- expect: UnequalTerms
-- because: tested (length Ps)
module CA34G.NoTest where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30E.Plan using (Plan ; in-order ; forest-of)
open import CA33G.Controls using (by-first)
open import CA33G.Sum using (Terms ; upper-limit)
open import CA34G.Controls
open import CA34G.Exact
open import CA34G.Forests
open import Kics.Runtime using (_≤_)

accepted : (Q : Plan 0 3) → 3 ≤ upper-limit by-first (forest-of Q) (in-order Q triangle)
accepted = never-above triangle by-first refl

refused : (Ps : Terms 2) (as : Family (Block 2) 3) (Q : Plan 0 3) → highest (limits-by separate Ps as) ≤ upper-limit Ps (forest-of Q) (in-order Q as)
refused Ps as = never-above as Ps refl
