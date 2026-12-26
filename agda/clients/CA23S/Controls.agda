{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23S, closed runs with results written by hand, on CA21J's searches. The names are the
-- path's bit `which`, x as a common bit, and x as the caller sees it.
module CA23S.Controls where

open import Kics.Base
open import Kics.Runtime using (_≤_ ; status ; exhausted ; cut)
open import CA13H.Language using (Val ; Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA19D.Spec using (Search)
open import CA19D.Controls using (x-is)
open import CA20E.Count using (runtime)
open import CA20E.Controls using (key ; key-distinct)
open import CA21J.Tuples using (Selection)
open import CA21J.Exact using (now)
open import CA21J.Controls using (seen-x ; common-x ; which ; just-x ; just-which ; both ; ⟨_⟩ ; ⟨_∣_⟩ ; cut-left ; shared)
open import CA23S.Lists
open import CA23S.Universe
open import CA23S.Exact
open import CA23S.Bounds

seen-tuples : {j : Nat} → Nat → Selection 3 j → Problem 1 → Search 2 1 → List (Val j)
seen-tuples {j} f s cs t = now 2 1 j key key-distinct s cs t f

can-be : {j : Nat} → Selection 3 j → Problem 1 → List (Val j)
can-be {j} s cs = universe 2 1 j s cs

x-twice : Selection 3 2
x-twice = just-x , seen-x

------------------------------------------------------------------------
-- 1. Universes

plain : (can-be just-x [] ≡ ⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) × (can-be both [] ≡ ⟨ false ∣ false ⟩ ∷ ⟨ true ∣ false ⟩ ∷ ⟨ false ∣ true ⟩ ∷ ⟨ true ∣ true ⟩ ∷ [])
plain = refl , refl

-- One name twice: two tuples, and there are four bit strings.
twice : can-be x-twice [] ≡ ⟨ false ∣ false ⟩ ∷ ⟨ true ∣ true ⟩ ∷ []
twice = refl

twice-loose : suc (size (can-be x-twice [])) ≤ twice^ 2
twice-loose = repeated 2 1 2 x-twice [] (inl tt) (inr (inl tt)) (λ ()) refl

-- A preset bit, and conditions that contradict each other
given-x : (can-be just-x (x-is true) ≡ ⟨ true ⟩ ∷ []) × (can-be both (x-is true) ≡ ⟨ false ∣ true ⟩ ∷ ⟨ true ∣ true ⟩ ∷ [])
        × (can-be both (inl tt is true ∷ inl tt is false ∷ []) ≡ [])
given-x = refl , refl , refl

-- Two seen bits that the caller wants equal, or different. Neither of them is fixed.
two-seen : Selection 4 2
two-seen = (tt , inr (inl tt)) , inl tt

linked : (universe 2 2 2 two-seen (inl tt ≐ inr (inl tt) ∷ []) ≡ ⟨ false ∣ false ⟩ ∷ ⟨ true ∣ true ⟩ ∷ [])
       × (universe 2 2 2 two-seen (inl tt ≢ inr (inl tt) ∷ []) ≡ ⟨ true ∣ false ⟩ ∷ ⟨ false ∣ true ⟩ ∷ [])
linked = refl , refl

-- No bit selected
no-bit : (can-be {0} tt [] ≡ tt ∷ []) × (can-be {0} tt (inl tt is true ∷ inl tt is false ∷ []) ≡ [])
no-bit = refl , refl

------------------------------------------------------------------------
-- 2. Complete at a cut. Fuel 1 stops the left alternative.

at-cut : status (runtime 2 1 key 1 cut-left) ≡ cut
at-cut = refl

full-at-cut : (g : Nat) → seen-tuples (1 + g) just-x [] cut-left ≡ seen-tuples 1 just-x [] cut-left
full-at-cut = saturated-stays 2 1 1 key key-distinct just-x [] cut-left 1 refl

-- With x twice, too. Against 2^2 this would never be found out, whatever the fuel.
twice-at-cut : (g : Nat) → seen-tuples (1 + g) x-twice [] cut-left ≡ seen-tuples 1 x-twice [] cut-left
twice-at-cut = saturated-stays 2 1 2 key key-distinct x-twice [] cut-left 1 refl

never-four : (size (seen-tuples 1 x-twice [] cut-left) ≡ 2) × (size (seen-tuples 9 x-twice [] cut-left) ≡ 2) × (twice^ 2 ≡ 4)
never-four = refl , refl , refl

-- And with a preset bit: one tuple is all.
given-at-cut : (g : Nat) → seen-tuples (1 + g) just-x (x-is true) cut-left ≡ ⟨ true ⟩ ∷ []
given-at-cut = saturated-stays 2 1 1 key key-distinct just-x (x-is true) cut-left 1 refl

-- Contradicting conditions: nothing can come, and fuel 0 shows it.
nothing-can : (g : Nat) → seen-tuples g just-x (inl tt is true ∷ inl tt is false ∷ []) cut-left ≡ []
nothing-can = saturated-stays 2 1 1 key key-distinct just-x (inl tt is true ∷ inl tt is false ∷ []) cut-left 0 refl

-- What isn't known here: that x as the caller sees it is the common bit x in this program.
-- The list is complete with 2 tuples, and the universe has 4.
same-in-program : (size (seen-tuples 9 (just-x , common-x) [] shared) ≡ 2) × (size (can-be (just-x , common-x) []) ≡ 4)
                × (status (runtime 2 1 key 9 shared) ≡ exhausted)
same-in-program = refl , refl , refl

------------------------------------------------------------------------
-- 3. An earlier insertion. At fuel 1 only the right alternative has answered.

before after : List (Val 1)
before = seen-tuples 1 just-which [] cut-left
after  = seen-tuples 2 just-which [] cut-left

inserted : (before ≡ ⟨ true ⟩ ∷ []) × (after ≡ ⟨ false ⟩ ∷ ⟨ true ⟩ ∷ [])
inserted = refl , refl

entry-at : {j : Nat} (s : Selection 3 j) (f : Nat) (v : Val j) → v ∈ seen-tuples f s [] cut-left → Entry 2 1 j key key-distinct s [] cut-left f
entry-at {j} s = first-entry 2 1 j key key-distinct s [] cut-left

old : Entry 2 1 1 key key-distinct just-which [] cut-left 1
old = entry-at just-which 1 ⟨ true ⟩ (inl refl)

place-in : {j : Nat} {s : Selection 3 j} {f : Nat} → Entry 2 1 j key key-distinct s [] cut-left f → Nat
place-in {j} {s} = number 2 1 j key key-distinct s [] cut-left

refined : {j : Nat} {s : Selection 3 j} {f : Nat} (g : Nat) → Entry 2 1 j key key-distinct s [] cut-left f → Entry 2 1 j key key-distinct s [] cut-left (f + g)
refined {j} {s} {f} g = refine 2 1 j key key-distinct s [] cut-left f g

-- Its number goes from 0 to 1, and its value stays.
renumbered : (place-in old ≡ 0) × (place-in (refined 1 old) ≡ 1) × (Entry.value (refined 1 old) ≡ ⟨ true ⟩)
renumbered = refl , refl , refl

-- Wrong: a tuple is named by its place.
at-place : {j : Nat} → Nat → List (Val j) → Maybe (Val j)
at-place n       []       = nothing
at-place zero    (v ∷ vs) = just v
at-place (suc n) (v ∷ vs) = at-place n vs

Named-by-place : Set
Named-by-place = (n f g : Nat) (v : Val 1) → at-place n (seen-tuples f just-which [] cut-left) ≡ just v → at-place n (seen-tuples (f + g) just-which [] cut-left) ≡ just v
not-by-place : Named-by-place → ⊥
not-by-place h with h 0 1 1 ⟨ true ⟩ refl
... | ()

------------------------------------------------------------------------
-- 4. The witness. x true is first shown by the right alternative, which has no private bit. At
-- fuel 2 the left one shows it as well, with two private bits, and it is the first there.

private-bits : {j : Nat} {s : Selection 3 j} {f : Nat} → Entry 2 1 j key key-distinct s [] cut-left f → Nat
private-bits e = fst (snd (Entry.proof e))

x-true : (f : Nat) → ⟨ true ⟩ ∈ seen-tuples f just-x [] cut-left → Entry 2 1 1 key key-distinct just-x [] cut-left f
x-true f = entry-at just-x f ⟨ true ⟩

witness-kept : (private-bits (x-true 1 (inr (inl refl))) ≡ 0) × (private-bits (refined 1 (x-true 1 (inr (inl refl)))) ≡ 0) × (private-bits (x-true 2 (inr (inl refl))) ≡ 2)
witness-kept = refl , refl , refl
