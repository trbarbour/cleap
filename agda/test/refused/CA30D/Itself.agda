{-# OPTIONS --safe --cubical-compatible #-}

-- A block's forest is over the blocks before it. With an edge to the block itself, the "triple" would be a pair counted again. The second block has one block before it, and so no edge to choose.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA30D.Itself where

open import Kics.Base
open import CA30D.Triples

accepted : Plan 3
accepted = ((tt , tt) , (tt , nothing)) , ((tt , nothing) , just (inl tt))

refused : Plan 2
refused = (tt , tt) , (tt , just (inl tt))
