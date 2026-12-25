{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14B, all that a client needs. The machine and its states aren't in scope
-- here, and no type of these names mentions them.
module CA14B.Client where

open import CA11F.Machine using (Phase; paused; finished) public
open import CA14B.Policy public
open import CA14B.Loop using (consume) public
