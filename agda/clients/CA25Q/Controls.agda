{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25Q, the controls. `draws` is CA11J's certified program that finds (2 , 0) more
-- than once. The notes are written by hand.
module CA25Q.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (Request; _answers-within_; more)
open import CA11J.RoundsStores using (Keeping; list; compressed; moreᶜ)
open import CA17A.Sorting using (map)
open import CA19I.Stores using (Origin)
open import CA23C.Origins using (Path; labelled)
open import CA23C.Trace
open import CA24C.Observed using (notes)
open import CA24D.Notes using (answers-in)
open import CA25Q.Compressed
open import CA25Q.Doubled
open import CA25Q.Forms

private
  pattern l = false
  pattern r = true

-- The notes for q transitions after some requests, with paths and without.
with-paths : (h : Keeping) (p : Linked) (rs : List Request) (q : Nat) → Trace _
with-paths h p rs q = notes h q (place-after h 0 (labelled [] (shape p)) rs)
values-only : (h : Keeping) (p : Linked) (rs : List Request) (q : Nat) → Trace _
values-only h p rs q = notes h q (place-after h 0 (shape p) rs)

-- After n answers, and so many transitions without one.
after : (n silents : Nat) → List Request
after n s = (n answers-within 100) ∷ (1 answers-within s) ∷ []

opaque
  unfolding more moreᶜ

  ----------------------------------------------------------------------
  -- One program, and an equal answer twice. The compressed store stands just before the
  -- second answer, and the list just before the fourth.

  equal-returns : values-only compressed draws (after 1 2) 1 ≡ values-only list draws (after 3 0) 1
  equal-returns = refl
  their-labels : (with-paths compressed draws (after 1 2) 1 ≡ yields (r ∷ r ∷ l ∷ [] , 2 , 0) going)
               × (with-paths list draws (after 3 0) 1 ≡ yields (r ∷ r ∷ l ∷ l ∷ [] , 2 , 0) going)
  their-labels = refl , refl

  -- One place, reached by other requests on the other store.
  one-place : with-paths compressed draws (after 1 0) 10 ≡ with-paths list draws ((0 answers-within 9) ∷ (1 answers-within 3) ∷ (1 answers-within 100) ∷ []) 10
  one-place = refl

  ----------------------------------------------------------------------
  -- Two compiled forms, each after one answer. The next two answers have the same evidence.
  -- The second form makes each choice twice.

  first-form : with-paths compressed draws (after 1 0) 9
             ≡ silent (silent (yields (r ∷ r ∷ l ∷ [] , 2 , 0) (silent (silent (silent (silent (silent (yields (l ∷ r ∷ l ∷ l ∷ [] , 2 , 1) going))))))))
  first-form = refl
  second-form : answers-in (with-paths list (doubled draws) (after 1 0) 17) ≡ (r ∷ r ∷ r ∷ r ∷ l ∷ l ∷ [] , 2 , 0) ∷ (l ∷ l ∷ r ∷ r ∷ l ∷ l ∷ l ∷ l ∷ [] , 2 , 1) ∷ []
  second-form = refl

  -- Notes for one budget aren't those of the other form, with values only either.
  other-transitions : (values-only compressed draws (after 1 0) 3 ≡ silent (silent (yields (2 , 0) going))) × (values-only list (doubled draws) (after 1 0) 3 ≡ silent (silent (silent going)))
  other-transitions = refl , refl

  as-many-before : given-by compressed 0 (shape draws) (after 1 0) ≡ given-by list 0 (shape (doubled draws)) (after 1 0)
  as-many-before = refl
  two-noted : (length (answers-in (with-paths compressed draws (after 1 0) 9)) ≡ 2) × (length (answers-in (with-paths list (doubled draws) (after 1 0) 17)) ≡ 2)
  two-noted = refl , refl

private
  apart : {v : Nat × Nat} {t u : Trace (Path × (Nat × Nat))} → yields (r ∷ r ∷ l ∷ [] , v) t ≡ yields (r ∷ r ∷ l ∷ l ∷ [] , v) u → ⊥
  apart ()

-- So the two equal returns have other evidence, for one transition.
other-evidence : evidence-of draws 0 (after 1 2) 1 ≡ evidence-of draws 0 (after 3 0) 1 → ⊥
other-evidence e = apart (trans (sym (fst their-labels)) (trans (same-labels draws compressed list 0 0 (after 1 2) (after 3 0) 1 e) (snd their-labels)))

-- The evidence of the two forms is the same, answer for answer, and the paths aren't. First for
-- any program: with `draws` in its place, Agda took minutes to compare the two sides.
private
  same-for-any : (p : Linked) (first : Nat) (h h′ : Keeping) (rs rs′ : List Request) (q q′ : Nat)
               → given-by h first (shape p) rs ≡ given-by h′ first (shape (doubled p)) rs′
               → length (answers-in (notes h q (place-after h first (labelled [] (shape p)) rs))) ≡ length (answers-in (notes h′ q′ (place-after h′ first (labelled [] (shape (doubled p))) rs′)))
               → _≡_ {A = List (Origin p)} (answers-in (evidence-of p first rs q)) (answers-in (evidence-of (doubled p) first rs′ q′))
  same-for-any p first h h′ rs rs′ q q′ as-many counts =
    equally-many (ty p) (source p) (shape p) (shape (doubled p)) (link p) (link (doubled p)) first first (doubled-order p first) h h′ rs rs′ as-many q q′
      (trans (sym (as-noted p first rs h q)) (trans counts (as-noted (doubled p) first rs′ h′ q′)))

same-answers : _≡_ {A = List (Origin draws)} (answers-in (evidence-of draws 0 (after 1 0) 9)) (answers-in (evidence-of (doubled draws) 0 (after 1 0) 17))
same-answers = same-for-any draws 0 compressed list (after 1 0) (after 1 0) 9 17 as-many-before (trans (fst two-noted) (sym (snd two-noted)))

other-paths : answers-in (with-paths compressed draws (after 1 0) 9) ≡ answers-in (with-paths list (doubled draws) (after 1 0) 17) → ⊥
other-paths e = differ (trans (sym (cong answers-in first-form)) (trans e second-form))
  where
  differ : {v w : Path × (Nat × Nat)} → _≡_ {A = List (Path × (Nat × Nat))} ((r ∷ r ∷ l ∷ [] , 2 , 0) ∷ v ∷ []) ((r ∷ r ∷ r ∷ r ∷ l ∷ l ∷ [] , 2 , 0) ∷ w ∷ []) → ⊥
  differ ()
