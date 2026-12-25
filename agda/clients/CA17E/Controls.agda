{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17E, the controls. The lists are written by hand. `draws` at fuel 4 is a generated program that is cut in the
-- middle, goes on to the right of the cut, and finds the value (2,1) in two ways, at the second and the fourth place.
module CA17E.Controls where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime
open import CA10A.Answers using (founded)
open import CA10E.Budgets using (index)
open import CA10J.Linked
open import CA11E.Price using (price)
open import CA11J.Controls using (draws; found)
open import CA11J.Engines
open import CA11J.Streams
open import CA13A.Controls using (cut-then)
import CA10F.Workload as W
open import CA17E.Reader
open import CA17E.Boundary using (place; can't-know)
open import CA17E.Certified

private
  numbers : Stream Nat
  numbers = stream-by compressed 2 (W.tree W.chain 2)

------------------------------------------------------------------------
-- No place, exactly as many as there are answers, and one more

nothing-asked : read 0 _+_ 0 numbers ≡ (0 , nothing)
nothing-asked = refl

exactly-three : read 3 _+_ 0 numbers ≡ (3 , nothing)
exactly-three = refl

one-more-place : read 4 _+_ 0 numbers ≡ (3 , just exhausted)
one-more-place = refl

-- Without any answer the end stands at the first place.
end-first : (read 0 _+_ 0 (done {A = Nat} cut) ≡ (0 , nothing)) × (read 1 _+_ 0 (done {A = Nat} cut) ≡ (0 , just cut))
end-first = refl , refl

-- A cut on the left, and an answer to the right of it.
cut-left : (read 1 _+_ 0 (stream-by compressed 1 cut-then) ≡ (7 , nothing)) × (read 2 _+_ 0 (stream-by compressed 1 cut-then) ≡ (7 , just cut))
cut-left = refl , refl

-- The end is asked for only with a place left: a reader that is satisfied doesn't look, whatever comes.
blind : read 2 _+_ 0 (yield 2 (yield 1 (done exhausted))) ≡ read 2 _+_ 0 (yield 2 (yield 1 (done cut)))
blind = can't-know 2 _+_ 0 (2 ∷ 1 ∷ []) exhausted cut tt

------------------------------------------------------------------------
-- A value that is found twice

module Four (s : Store) = Reading s draws 4 4

four : (s : Store) → Four.part s ≡ taken ((2 , 2) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []) nothing
four list       = refl
four trie       = refl
four compressed = refl

module F = Four compressed

second fourth : (2 , 1) ∈ front F.part
second = inr (inl refl)
fourth = inr (inr (inr (inl refl)))

-- They keep their numbers in the whole stream and in an engine's list,
_ : index (answers (decode F.whole)) (place 4 F.whole fourth) ≡ 3
_ = refl
_ : F.in-engine (compressed with-join strict) fourth ≡ inr (inr (inr (inl refl)))
_ = refl

-- and have two derivations.
two-ways : F.derived second ≡ F.derived fourth → ⊥
two-ways e = apart (F.derived-once second fourth e)
  where
  apart : second ≡ fourth → ⊥
  apart ()

------------------------------------------------------------------------
-- The end of the same run, which is a cut

module Whole = Reading compressed draws 4 11

ends-cut : ended Whole.part ≡ just cut
ends-cut = refl

read-ten : front Whole.part ≡ found
read-ten = refl

-- With more fuel it ends in `exhausted`, and then the answers are the derivations.
module Finished = Reading compressed (member W.chain 2) 2 4

finished : ended Finished.part ≡ just exhausted
finished = refl

every-number : {v : Nat} → v ∈ front Finished.part → Finished.Yields v
every-number = Finished.derived

none-left : Finished.Yields 3 → ⊥
none-left = Finished.absent-from finished 3 λ { (inr (inr (inr ()))) }

------------------------------------------------------------------------
-- A cut that hides nothing but failures. All there is was read, and the reader is told `cut`. So `exhausted` is enough for
-- completeness and isn't needed; `Certified.covers` and `covered` say what is.

hides-failure : Tree Nat
hides-failure = choice (false ∷ []) (choice (true ∷ []) fail fail) (ret 7)

told-cut : read 2 _+_ 0 (stream-by compressed 1 hides-failure) ≡ (7 , just cut)
told-cut = refl

nothing-more : {v : Nat} (d : Derivation [] hides-failure v) → price [] hides-failure d ≤ 1
nothing-more (inl (inl ()))
nothing-more (inl (inr ()))
nothing-more (inr e) = tt
