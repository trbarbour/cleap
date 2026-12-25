{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13C, for a generated program. The labels are derivations of its source, by
-- the one translation of CA10J's `Linked`, so exactly once is a statement about them.
module CA13C.Source where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import Search.Programs using (two-zeros)
open import CA10J.Linked
open import CA11F.Machine
open import CA11F.Work using (work)
open import CA11F.Linked using (module Of)
open import CA13C.Delivery
open import CA13C.Ghost

module Through (p : Linked) (n : Nat) where

  Yields : Val (ty p) → Set
  Yields v = _yields_ {ty p} (source p) v

  open Received n [] (shape p) (Of.name p n)
    (λ v d d′ e → trans (sym (to-from (link p v) d)) (trans (cong (to (link p v)) e) (to-from (link p v) d′))) public

  begun : State (Val (ty p))
  begun = start n [] (shape p)

  -- Every way in which the source yields a value is given once, when the run ends exhausted.
  source-once : (τ : Trace) → Settled (after τ begun) → Exhausted (seen (after τ begun)) → {v : Val (ty p)} (y : Yields v) → ExactlyOnce τ y
  source-once τ s e {v} y = subst (ExactlyOnce τ) (from-to (link p v) y) (exactly-once-all τ s e (to (link p v) y))

-- The generated `twoWayPair` has one value with two source derivations.
module Zeros = Through (query two-zeros) 1

zeros : Nat × Nat
zeros = 0 , 0

in-two-parts : Trace
in-two-parts = go 3 ∷ take ∷ go 2 ∷ take ∷ []

zeros-given : releases in-two-parts Zeros.begun ≡ (zeros ∷ []) ∷ (zeros ∷ []) ∷ []
zeros-given = refl

zeros-once : (y : Zeros.Yields zeros) → Zeros.ExactlyOnce in-two-parts y
zeros-once = Zeros.source-once in-two-parts (tt , refl) tt
