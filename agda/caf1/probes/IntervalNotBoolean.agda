{-# OPTIONS --safe --cubical #-}
-- Issue 9032: x ∧ ~ x isn't i0 in Agda's interval, though it holds at no end point. That is why it may not be dropped.
module IntervalNotBoolean where

open import Prelude
open import FaceDistinct using (Same; same)

wrong : (x : I) → Same (x ∧ ~ x) i0
wrong x = same
