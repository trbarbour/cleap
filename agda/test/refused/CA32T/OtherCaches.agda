{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32T: caches belong to a request. Those for the keys `two`, `one` don't answer the numbers of `one`, `two`.
-- expect: UnequalTerms
-- because: !=
module CA32T.OtherCaches where

open import Kics.Base
open import CA32T.Controls
open import CA32T.Reader

mine : Caches across 2 [] 2 (snd two-first) 1
mine = fresh across 2 [] 2 (snd two-first) 1

accepted : List _
accepted = numbered across 2 [] 2 (snd two-first) mine 1 (1 ∷ [])

refused : List _
refused = numbered across 2 [] 2 (snd one-first) mine 1 (1 ∷ [])
