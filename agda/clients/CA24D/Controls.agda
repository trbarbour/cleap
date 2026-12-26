{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24D, the controls. `draws` is CA11J's certified program that finds (2 , 0) at price
-- 3 once and at price 4 twice. The lists and paths are written by hand.
module CA24D.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
import CA10F.Workload as W
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.Rounds
open import CA11J.RoundsStores using (list; compressed; moreᶜ)
open import CA17A.Order using (cost)
open import CA17A.Sorting using (map)
open import CA17A.Words using (word)
open import CA18A.Occurrences using (_‼_; in-order)
open import CA19I.Controls using (of; second; fourth; their-places; apart)
open import CA19I.Stores using (Origin; origin; origins; certified-in)
open import CA23C.Origins using (Path; labelled)
open import CA23C.Trace
open import CA24D.Compiled
open import CA24D.Notes using (answers-in)
open import CA24D.Pages
open import CA24D.Projection

L : Tree (Path × (Nat × Nat))
L = labelled [] (shape draws)

private
  pattern l = false
  pattern r = true

------------------------------------------------------------------------
-- Two pages, with either store and split in two ways

opaque
  unfolding more moreᶜ

  -- The value (2 , 0) is on each page, with another path. The last side taken comes first.
  two-then-three : (first-of compressed 0 L (of 2) (of 3) ≡ (l ∷ l ∷ l ∷ [] , 2 , 2) ∷ (r ∷ r ∷ l ∷ [] , 2 , 0) ∷ [])
                 × (next-of compressed 0 L (of 2) (of 3) ≡ (l ∷ r ∷ l ∷ l ∷ [] , 2 , 1) ∷ (r ∷ r ∷ l ∷ l ∷ [] , 2 , 0) ∷ (l ∷ l ∷ r ∷ l ∷ [] , 2 , 1) ∷ [])
  two-then-three = refl , refl

  -- With the values only, nothing tells the two.
  values-only : map snd (next-of compressed 0 L (of 2) (of 3)) ≡ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []
  values-only = refl

  ----------------------------------------------------------------------
  -- One transition, just before each of them

  -- After n answers and so many transitions without one.
  before : (n silents : Nat) {A : Set} → Tree A → Session A
  before n q t = snd (serve ((n answers-within 100) ∷ (1 answers-within q) ∷ []) (by-rounds 0 t))

  notes-from : (n silents : Nat) {A : Set} → Tree A → Trace A
  notes-from n q t = trace 1 (before n q t)

  same-answer : notes-from 1 2 (shape draws) ≡ notes-from 3 0 (shape draws)
  same-answer = refl
  other-label : (notes-from 1 2 L ≡ yields (r ∷ r ∷ l ∷ [] , 2 , 0) going) × (notes-from 3 0 L ≡ yields (r ∷ r ∷ l ∷ l ∷ [] , 2 , 0) going)
  other-label = refl , refl

------------------------------------------------------------------------
-- The certificate reads two derivations there, and the paths are theirs

occurrence occurrence′ : Origin draws
occurrence  = origin compressed draws 0 (of 5) second
occurrence′ = origin compressed draws 0 (of 5) fourth

their-paths : (path-of draws occurrence ≡ r ∷ r ∷ l ∷ []) × (path-of draws occurrence′ ≡ r ∷ r ∷ l ∷ l ∷ [])
their-paths = cong turned (fst apart) , cong turned (snd apart)

same-value : fst occurrence ≡ fst occurrence′
same-value = refl

other-evidence : occurrence ≡ occurrence′ → ⊥
other-evidence e = differ (trans (sym (fst their-paths)) (trans (cong (path-of draws) e) (snd their-paths)))
  where
  differ : _≡_ {A = Path} (r ∷ r ∷ l ∷ []) (r ∷ r ∷ l ∷ l ∷ []) → ⊥
  differ ()

-- So a function of the value gives the same for both, and can't be the path.
no-function : (f : Nat × Nat → Path) → ((o : Origin draws) → f (fst o) ≡ path-of draws o) → ⊥
no-function f h = differ (trans (sym (fst their-paths)) (trans (sym (h occurrence)) (trans (h occurrence′) (snd their-paths))))
  where
  differ : _≡_ {A = Path} (r ∷ r ∷ l ∷ []) (r ∷ r ∷ l ∷ l ∷ []) → ⊥
  differ ()

------------------------------------------------------------------------
-- The same program with each choice made twice: the same evidence, and another path

-- The source is the same expression, so an origin of the one is an origin of the other.
other-paths : (path-of draws occurrence ≡ r ∷ r ∷ l ∷ []) × (path-of (repeated draws) occurrence ≡ r ∷ r ∷ r ∷ r ∷ l ∷ l ∷ [])
other-paths = fst their-paths , just-once (trans (sym (cong (at-once (path-of (repeated draws))) is-second)) refl)
  where
  at-once : {A B : Set} → (A → B) → Maybe A → Maybe B
  at-once f nothing  = nothing
  at-once f (just a) = just (f a)
  just-once : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e
  is-second : origins draws 0 ‼ 1 ≡ just occurrence
  is-second = trans (cong (origins draws 0 ‼_) (sym (fst their-places))) (certified-in compressed draws 0 (of 5) second)

-- A generated program does it as well. `triangle` uses a drawn number twice, and its tree
-- asks for that choice at each use. So a path is longer than the number of choices.
used-twice : Linked
used-twice = member W.full 1

choices-and-sides : List (Nat × Nat)
choices-and-sides = map (λ o → cost [] (shape used-twice) o , length (word [] (shape used-twice) o)) (in-order 0 (shape used-twice))

longer : choices-and-sides ≡ (1 , 2) ∷ (2 , 3) ∷ (2 , 3) ∷ []
longer = refl

------------------------------------------------------------------------
-- A side that was ruled out before has a path, and is never noted

ruled-out : Tree Nat
ruled-out = choice [] (ret 1) (choice [] (ret 2) (ret 3))

never : answers-in (trace 50 (by-rounds 5 (labelled [] ruled-out))) ≡ (l ∷ [] , 1) ∷ (r ∷ r ∷ [] , 3) ∷ []
never = refl
no-evidence : Derivation [] ruled-out 2 → ⊥
no-evidence (inl ())
no-evidence (inr ())
