{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, for a generated program with its source. The translation is fixed by
-- CA10J's `Linked`, so the evidence that is emitted before and after a pause names
-- derivations of one source in one way.
module CA11F.Linked where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import Search.Programs using (two-zeros)
open import CA10A.Answers using (Answers)
open import CA10J.Linked
open import CA10J.RightFirst using (left-first)
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Labelled

module Of (p : Linked) (n : Nat) where

  Yields : Val (ty p) → Set
  Yields v = _yields_ {ty p} (source p) v

  name : (v : Val (ty p)) → Derivation [] (shape p) v → Yields v
  name v = from (link p v)

  open Occurrences n [] (shape p) name
    (λ v d d′ e → trans (sym (to-from (link p v) d)) (trans (cong (to (link p v)) e) (to-from (link p v) d′))) public

  -- A drained run serves CA10A's client as the search itself does. A paused one is
  -- not served: `Answers` has a status, and neither status is right.
  served : (q : Nat) → Drained (resume q (start n [] (shape p))) → Answers {ty p} (source p) (reported (resume q (start n [] (shape p))))
  served q d = subst (Answers {ty p} (source p)) (sym (agrees q n [] (shape p) d)) (left-first p n)

-- The generated `twoWayPair` draws a zero in one of two ways and uses it twice. So
-- there is one value with two source derivations, and on each side the choice is met
-- again: five transitions. After three, one pair is found and the other is pending.
module Zeros = Of (query two-zeros) 1

zeros : Nat × Nat
zeros = 0 , 0

one-found : (values (Zeros.at-pause 3) ≡ zeros ∷ []) × (phase (resume 3 (start 1 [] (shape (query two-zeros)))) ≡ paused)
one-found = refl , refl
two-found : (values (Zeros.at-pause 5) ≡ zeros ∷ zeros ∷ []) × (phase (resume 5 (start 1 [] (shape (query two-zeros)))) ≡ finished exhausted)
two-found = refl , refl

at-3 : State⁺ (Zeros.Yields)
at-3 = resume⁺ 3 (start⁺ 1 [] (shape (query two-zeros)) Zeros.name)

held : zeros ∈ values (so-far⁺ at-3)
held = inl refl

-- Two more transitions. The client's position is the same one, with the same source
-- derivation, and the pair that has come after it has another.
held-stays : carry 2 at-3 held ≡ inl refl
held-stays = refl

held-reads : read (so-far⁺ (resume⁺ 2 at-3)) (carry 2 at-3 held) ≡ read (so-far⁺ at-3) held
held-reads = carry-reads 2 at-3 held

next-is-another : read (so-far⁺ (resume⁺ 2 at-3)) {zeros} (inr (inl refl)) ≡ read (so-far⁺ at-3) held → ⊥
next-is-another e = apart (Zeros.once 5 (inr (inl refl)) (inl refl) e)
  where
  apart : _≡_ {A = zeros ∈ values (Zeros.at-pause 5)} (inr (inl refl)) (inl refl) → ⊥
  apart ()
