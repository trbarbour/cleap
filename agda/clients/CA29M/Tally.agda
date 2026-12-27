{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, both accounts read off the stream. `Kept` splits every number, so nothing is cut off
-- at 0. The rest are sums that a reader can make, for the measured program too.
module CA29M.Tally where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA27M.Account using (bigger)
open import CA29M.Scoped

private variable
  C : Set

-- `live` entries, `free` places and work for `w` visits. A record that is given up leaves the
-- places as they were and the work lighter. At the end no record is alive.
Kept : (live free w : Nat) → Stream (Event C) → Set
Kept live free w (yield (found _) s)      = Kept live free w s
Kept live free w (yield (has-keys c) s)       = Σ Nat λ w′ → (c + w′ ≡ w) × Kept live free w′ s
Kept live free w (yield (no-keys c) s)    = (c ≡ w) × Kept live free 0 s
Kept live free w (yield (made k c) s)     = Σ Nat λ free′ → Σ Nat λ w′ → (k + free′ ≡ free) × (c + w′ ≡ w) × Kept (k + live) free′ w′ s
Kept live free w (yield (no-place k c) s) = Σ Nat λ w′ → (k ≡ free) × (c + w′ ≡ w) × Kept live free w′ s
Kept live free w (yield (no-work k c) s)  = Σ Nat λ free′ → (k + free′ ≡ free) × (c ≡ w) × Kept live free 0 s
Kept live free w (yield (released k) s)   = Σ Nat λ rest → (k + rest ≡ live) × Kept rest (k + free) w s
Kept live free w (done _)                 = live ≡ 0

-- The highest number of entries that exist at one time, with those of a record that is given up
highest : Nat → Stream (Event C) → Nat
highest live (yield (found _) s)      = highest live s
highest live (yield (has-keys _) s)       = highest live s
highest live (yield (no-keys _) s)    = highest live s
highest live (yield (made k _) s)     = highest (k + live) s
highest live (yield (no-place k _) s) = bigger (k + live) (highest live s)
highest live (yield (no-work k _) s)  = bigger (k + live) (highest live s)
highest live (yield (released k) s)   = bigger live (highest (live - k) s)
highest live (done _)                 = live

-- All visits that were paid, and those before the first pair
spent : Stream (Event C) → Nat
spent (yield (found _) s)      = spent s
spent (yield (has-keys c) s)       = c + spent s
spent (yield (no-keys c) s)    = c + spent s
spent (yield (made _ c) s)     = c + spent s
spent (yield (no-place _ c) s) = c + spent s
spent (yield (no-work _ c) s)  = c + spent s
spent (yield (released _) s)   = spent s
spent (done _)                 = 0

spent-first : Stream (Event C) → Nat
spent-first (yield (found _) s)      = 0
spent-first (yield (has-keys c) s)       = c + spent-first s
spent-first (yield (no-keys c) s)    = c + spent-first s
spent-first (yield (made _ c) s)     = c + spent-first s
spent-first (yield (no-place _ c) s) = c + spent-first s
spent-first (yield (no-work _ c) s)  = c + spent-first s
spent-first (yield (released _) s)   = spent-first s
spent-first (done _)                 = 0
