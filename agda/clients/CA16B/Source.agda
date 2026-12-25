{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16B, for a generated program: the labels are derivations of its source, by the
-- one translation of CA10J's `Linked`.
module CA16B.Source where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import Search.Consumer using (first; second)
open import Search.Programs using (two-zeros)
open import CA10J.Linked
open import CA11C.Compressed using (leaf)
open import CA11C.Agreement using () renaming (start to nothing-decided)
open import CA11F.Labelled using (Entry)
open import CA11F.Linked using (module Of)
open import CA11F.Machine using (paused; finished)
open import CA13B.Machine
open import CA13C.Delivery using (go; take; Trace; flat)
open import CA16B.Names
open import CA16B.Once
open import CA16B.Run

module Through (p : Linked) (n : Nat) where

  Yields : Val (ty p) → Set
  Yields v = _yields_ {ty p} (source p) v

  open Received n (shape p) (Of.name p n)
    (λ v d d′ e → trans (sym (to-from (link p v) d)) (trans (cong (to (link p v)) e) (to-from (link p v) d′))) public

  -- Every way in which the source yields a value is given once, when the run ends exhausted.
  source-once : (τ : Trace) → Settled (after τ begun) → Exhausted (seen (after τ begun)) → {v : Val (ty p)} (y : Yields v) → ExactlyOnce τ y
  source-once τ s e {v} y = subst (ExactlyOnce τ) (from-to (link p v) y) (exactly-once-all τ s e (to (link p v) y))

------------------------------------------------------------------------
-- The generated `twoWayPair` has one value with two source derivations

module Zeros = Through (query two-zeros) 1

zeros : Nat × Nat
zeros = 0 , 0

in-two-parts : Trace
in-two-parts = go 3 ∷ take ∷ go 2 ∷ take ∷ []

zeros-given : releases in-two-parts Zeros.begun ≡ (zeros ∷ []) ∷ (zeros ∷ []) ∷ []
zeros-given = refl

zeros-seen : views in-two-parts Zeros.begun
           ≡ view nothing paused 1 ∷ view (just (zeros ∷ [])) paused 1 ∷ view nothing (finished exhausted) 0 ∷ view (just (zeros ∷ [])) (finished exhausted) 0 ∷ []
zeros-seen = refl

zeros-once : (y : Zeros.Yields zeros) → Zeros.ExactlyOnce in-two-parts y
zeros-once = Zeros.source-once in-two-parts (tt , refl) tt

-- The first release is the left way of `twoWayPair`, and the second the right one.
first-zero second-zero : zeros ∈ delivered in-two-parts Zeros.begun
first-zero  = inl refl
second-zero = inr (inl refl)

zeros-which : (Zeros.label in-two-parts first-zero ≡ first) × (Zeros.label in-two-parts second-zero ≡ second)
zeros-which = refl , refl

------------------------------------------------------------------------
-- The same run with the two branch labels exchanged. The program that runs is the same,
-- so its releases are, and only the names say that something is wrong.

exchanged : (v : Nat × Nat) → Derivation [] (shape (query two-zeros)) v → Derivation [] (shape (query two-zeros)) v
exchanged v (inl p) = inr p
exchanged v (inr p) = inl p

crossed : State⁺ Zeros.Yields
crossed = start⁺ 1 leaf (shape (query two-zeros)) (λ v w → Of.name (query two-zeros) 1 v (exchanged v (derive {t = leaf} {δ = []} nothing-decided (shape (query two-zeros)) {v} w)))

crossed-unseen : (erase crossed ≡ Zeros.begun) × (releases in-two-parts (erase crossed) ≡ (zeros ∷ []) ∷ (zeros ∷ []) ∷ [])
crossed-unseen = refl , refl

crossed-names : (given-from in-two-parts crossed ≡ (zeros , second) ∷ (zeros , first) ∷ [])
              × (Zeros.given in-two-parts ≡ (zeros , first) ∷ (zeros , second) ∷ [])
crossed-names = refl , refl
