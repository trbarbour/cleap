{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8, a consumer in the core. It uses the inverse laws of the certificate,
-- on any input, and the predicted results below test the statements on closed ones.
module Search.Consumer where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import Search.Certificate
open import Search.Positions
open import Search.Programs
open import Search.Sources
open import Search.UpTo

------------------------------------------------------------------------
-- Any query, any fuel, any value

module _ (q : Query) (fuel : Nat) where
  private c = certified q fuel

  -- After an exhausted run: every source derivation of `v` is listed at a
  -- position, and the explicit inverse finds it.
  listed : (x : Exhausted (status (result q fuel))) (v : Val (type q)) (d : _yields_ {type q} (source-of q) v)
         → to (enumerateS c x v) (from (enumerateS c x v) d) ≡ d
  listed x v = to-from (enumerateS c x v)

  -- And no position is lost or doubled on the way.
  recovered : (x : Exhausted (status (result q fuel))) (v : Val (type q)) (j : Fin (copies c v))
            → from (enumerateS c x v) (to (enumerateS c x v) j) ≡ j
  recovered x v = from-to (enumerateS c x v)

  one-each : (x : Exhausted (status (result q fuel))) (v : Val (type q)) (j k : Fin (copies c v))
           → to (enumerateS c x v) j ≡ to (enumerateS c x v) k → j ≡ k
  one-each x v j k e = trans (sym (recovered x v j)) (trans (cong (from (enumerateS c x v)) e) (recovered x v k))

  -- A value that isn't in the list of an exhausted run has no source derivation.
  absent : Exhausted (status (result q fuel)) → (v : Val (type q)) → (v ∈ answers (result q fuel) → ⊥) → _yields_ {type q} (source-of q) v → ⊥
  absent x v n d = n (from (complete c x) d)

------------------------------------------------------------------------
-- The table of doc/TASK-CA8.md, written by hand

_ : result (up-to 0) 0 ≡ outcome (0 ∷ []) exhausted
_ = refl
_ : result (up-to 1) 0 ≡ outcome [] cut
_ = refl
_ : result (up-to 1) 1 ≡ outcome (1 ∷ 0 ∷ []) exhausted
_ = refl
_ : result (up-to 2) 0 ≡ outcome [] cut
_ = refl
_ : result (up-to 2) 1 ≡ outcome (2 ∷ []) cut
_ = refl
_ : result (up-to 2) 2 ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : result (up-to 5) 5 ≡ outcome (5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl

-- Cut, with an answer: it has its source derivation, by soundness.
two-on-a-cut : _yields_ {type (up-to 2)} (source-of (up-to 2)) 2
two-on-a-cut = source (certified (up-to 2) 1) (inl refl)

-- A cut proves nothing about the fibre of 1, which has a derivation though it
-- isn't in the list. So exactness would be false of this run.
one-is-missing : (1 ∈ answers (result (up-to 2) 1) → ⊥) × _yields_ {type (up-to 2)} (source-of (up-to 2)) 1
one-is-missing = (λ { (inl ()) ; (inr ()) }) , source (certified (up-to 2) 2) (inr (inl refl))

cut-is-not-exact : ({v : Nat} → v ∈ answers (result (up-to 2) 1) ≅ Derivation [] (tree (up-to 2)) v) → ⊥
cut-is-not-exact e = fst one-is-missing (from e (to (translation-of (up-to 2) 1) (snd one-is-missing)))

-- 3 is absent from an exhausted run, which had more fuel than it needed.
no-three : _yields_ {type (up-to 2)} (source-of (up-to 2)) 3 → ⊥
no-three = absent (up-to 2) 7 tt 3 λ { (inl ()) ; (inr (inl ())) ; (inr (inr (inl ()))) ; (inr (inr (inr ()))) }

------------------------------------------------------------------------
-- Multiplicity. `twoWayPair` yields the pair of zeros twice.

zeros : Nat × Nat
zeros = 0 , 0

two : Certificate {type two-zeros} (source-of two-zeros) (tree two-zeros) 1 (result two-zeros 1)
two = certified two-zeros 1

two-copies : copies two zeros ≡ 2
two-copies = refl

Occurrence : Set
Occurrence = _yields_ {type two-zeros} (source-of two-zeros) zeros

first second : Occurrence
first  = to (enumerateS two tt zeros) (inl tt)
second = to (enumerateS two tt zeros) (inr (inl tt))

two-occurrences : first ≡ second → ⊥
two-occurrences e = different (one-each two-zeros 1 tt zeros (inl tt) (inr (inl tt)) e)
  where
  different : _≡_ {A = Fin 2} (inl tt) (inr (inl tt)) → ⊥
  different ()

-- The two positions swapped: as good a one-to-one correspondence, with the same
-- count, and it sends a position to the wrong occurrence.
swap : Fin 2 ≅ Fin 2
swap = iso turn turn back back
  where
  turn : Fin 2 → Fin 2
  turn (inl tt)       = inr (inl tt)
  turn (inr (inl tt)) = inl tt
  back : (j : Fin 2) → turn (turn j) ≡ j
  back (inl tt)       = refl
  back (inr (inl tt)) = refl

swapped : Fin (copies two zeros) ≅ Occurrence
swapped = swap ∘≅ enumerateS two tt zeros

wrong-listing : ByPosition two zeros (to swapped) → ⊥
wrong-listing f = two-occurrences (trans (by-position two tt zeros (inl tt)) (sym (f (inl tt))))
