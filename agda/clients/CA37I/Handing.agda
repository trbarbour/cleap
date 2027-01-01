{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37I, a text on its way back to a release that knows no envelopes. `hand-over` takes the
-- envelope off only if it names the layout that this release writes. `strip` always takes it off,
-- and is here for comparison (CA37I.Mixing).
module CA37I.Handing where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA36I.Layouts using (Layout)
open import CA36I.Envelope

data Handed : Set where
  handed : List Symbol → Handed
  held   : Unopened → Handed           -- the text stays where it is, for the later release

hand-over : (old : Layout) → List Symbol → Handed
hand-over old text = by (look text)
  module Hand-over where
  if-same : Bool → Layout → List Symbol → Handed
  if-same true  _ inner = handed inner
  if-same false l _     = held (another-layout l)
  by : Seen → Handed
  by untagged         = handed text
  by other-version    = held an-other-version
  by unknown-layout   = held an-unknown-layout
  by (sealed l inner) = if-same (same-layout old l) l inner

strip : List Symbol → List Symbol
strip text = by (look text)
  module Strip where
  by : Seen → List Symbol
  by (sealed _ inner) = inner
  by _                = text
