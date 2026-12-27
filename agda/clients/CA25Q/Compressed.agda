{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25Q, CA24D's notes with source derivations, for a session of either store. CA24C
-- says that a store's notes are those of the list beside it, so the evidence is the same.
--
--   `labelled-notes`, `plain-notes`  the notes of a store are projections of the evidence;
--   `evidence-only`   and of no other;
--   `goes-on`         its answers go on in the source evidence where the requests ended.
--
-- Two places of ONE compiled program, each with its own store, first limit and requests:
--
--   `same-evidence`   the same labelled notes for q transitions mean the same evidence;
--   `no-caller`       then no caller with that budget sees a difference, with paths or without;
--   `told-by-steps`   the converse, by one list of requests;
--   `first-other-evidence`   no difference within q, or the least budget with other evidence.
module CA25Q.Compressed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Discrete)
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Session; Request; by-rounds; serve; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in; serve-in)
open import CA11J.RoundsStoresCertified using (Alike; serve-alike; opened-alike-in)
open import CA19I.Stores using (Origin; origins)
open import CA23C.Origins using (Path; labelled; map-notes)
open import CA23C.Trace using (Trace; ended; going; silent; yields; trace; Plan; Charge; Fair; steps; up-to)
open import CA24C.Observed
open import CA24C.Exact
open import CA24D.Notes
open import CA24D.Pages using (drop)
open import CA24D.Projection

private variable
  A : Set

-- The place where a search comes to by some requests, on either store.
place-after : (h : Keeping) (first : Nat) → Tree A → List Request → SessionIn h A
place-after h first t rs = snd (serve-in h rs (by-rounds-in h first t))

-- How many answers it gave on the way.
given-by : (h : Keeping) (first : Nat) → Tree A → List Request → Nat
given-by h first t rs = length (fst (serve-in h rs (by-rounds-in h first t)))

private
  beside : (h : Keeping) (first : Nat) (t : Tree A) (rs : List Request) → Alike h (place-after h first t rs) (snd (serve rs (by-rounds first t)))
  beside h first t rs = snd (serve-alike h rs _ _ (opened-alike-in h first t))

  on-the-list : (h : Keeping) (first : Nat) (t : Tree A) (rs : List Request) (q : Nat) → notes h q (place-after h first t rs) ≡ trace q (snd (serve rs (by-rounds first t)))
  on-the-list h first t rs q = notes-alike h q _ _ (beside h first t rs)

------------------------------------------------------------------------
-- The evidence of one place

module _ (p : Linked) (first : Nat) (rs : List Request) where

  opaque
    -- The store isn't in it.
    evidence-of : (q : Nat) → Trace (Origin p)
    evidence-of q = noted-evidence (evidence p first rs q)

  module _ (h : Keeping) (q : Nat) where

    opaque
      unfolding evidence-of

      labelled-notes : notes h q (place-after h first (labelled [] (shape p)) rs) ≡ map-notes (label p) (evidence-of q)
      labelled-notes = trans (on-the-list h first (labelled [] (shape p)) rs q) (sym (as-labelled (evidence p first rs q)))

      plain-notes : notes h q (place-after h first (shape p) rs) ≡ map-notes fst (evidence-of q)
      plain-notes = trans (on-the-list h first (shape p) rs q) (sym (as-plain (evidence p first rs q)))

      evidence-only : (e : Trace (Origin p)) → map-notes (label p) e ≡ notes h q (place-after h first (labelled [] (shape p)) rs) → e ≡ evidence-of q
      evidence-only e i = evidence-once p first rs q e (trans i (on-the-list h first (labelled [] (shape p)) rs q))

      goes-on : Σ (List (Origin p)) λ more → drop (given-by h first (shape p) rs) (origins p first) ≡ answers-in (evidence-of q) ++ more
      goes-on = later (evidence p first rs q) , trans (cong (λ vs → drop (length vs) (origins p first)) (fst (serve-alike h rs _ _ (opened-alike-in h first (shape p))))) (stretch (evidence p first rs q))

    -- As many answers as a reader of the labelled search counts.
    as-noted : length (answers-in (notes h q (place-after h first (labelled [] (shape p)) rs))) ≡ length (answers-in (evidence-of q))
    as-noted = trans (cong (λ t → length (answers-in t)) labelled-notes) (counted (evidence-of q))
      where
      counted : (t : Trace (Origin p)) → length (answers-in (map-notes (label p) t)) ≡ length (answers-in t)
      counted ended        = refl
      counted going        = refl
      counted (silent t)   = counted t
      counted (yields v t) = cong suc (counted t)

------------------------------------------------------------------------
-- Two places of one compiled program

module _ (p : Linked) (h h′ : Keeping) (first first′ : Nat) (rs rs′ : List Request) where

  private
    L = labelled [] (shape p)
    x  = place-after h first L rs
    x′ = place-after h′ first′ L rs′
    y  = place-after h first (shape p) rs
    y′ = place-after h′ first′ (shape p) rs′

    one-evidence : Nat → Set
    one-evidence q = evidence-of p first rs q ≡ evidence-of p first′ rs′ q

  same-evidence : (q : Nat) → notes h q x ≡ notes h′ q x′ → one-evidence q
  same-evidence q e = notes-once (label p) (label-once p) _ _ (trans (sym (labelled-notes p first rs h q)) (trans e (labelled-notes p first′ rs′ h′ q)))

  same-labels : (q : Nat) → one-evidence q → notes h q x ≡ notes h′ q x′
  same-labels q e = trans (labelled-notes p first rs h q) (trans (cong (map-notes (label p)) e) (sym (labelled-notes p first′ rs′ h′ q)))

  same-values : (q : Nat) → one-evidence q → notes h q y ≡ notes h′ q y′
  same-values q e = trans (plain-notes p first rs h q) (trans (cong (map-notes fst) e) (sym (plain-notes p first′ rs′ h′ q)))

  no-caller : (q : Nat) → one-evidence q → (c : Charge) → Fair c
            → ((P : Plan (Path × Val (ty p))) → watched-in h c q P x ≡ watched-in h′ c q P x′) × ((P : Plan (Val (ty p))) → watched-in h c q P y ≡ watched-in h′ c q P y′)
  no-caller q e c f = no-difference h h′ x x′ q (same-labels q e) c f , no-difference h h′ y y′ q (same-values q e) c f

  told-by-steps : (q : Nat) → replies-in h (steps q) x ≡ replies-in h′ (steps q) x′ → one-evidence q
  told-by-steps q e = same-evidence q (told-apart h h′ x x′ q e)

  -- The least budget with other evidence. One page of the labelled search shows it, and with
  -- less there is one evidence.
  record Other-evidence (q : Nat) : Set where
    field
      budget    : Nat
      in-reach  : budget ≤ q
      differs   : one-evidence budget → ⊥
      page-differs : replies-in h ((budget answers-within budget) ∷ []) x ≡ replies-in h′ ((budget answers-within budget) ∷ []) x′ → ⊥
      same-before  : (i : Nat) → suc i ≤ budget → (c : Charge) → Fair c → (P : Plan (Path × Val (ty p))) → watched-in h c i P x ≡ watched-in h′ c i P x′

  first-other-evidence : Discrete (Path × Val (ty p)) → (q : Nat) → one-evidence q ⊎ Other-evidence q
  first-other-evidence d q = by (search-difference h h′ x x′ d q)
    where
    by : (notes h q x ≡ notes h′ q x′) ⊎ First-difference h h′ x x′ q → one-evidence q ⊎ Other-evidence q
    by (inl e) = inl (same-evidence q e)
    by (inr D) = inr record
      { budget = budget ; in-reach = within ; page-differs = one-page ; same-before = none-with-less
      ; differs = λ e → one-page (no-difference-lists h h′ x x′ budget (same-labels budget e) ((budget answers-within budget) ∷ []) (as-much budget)) }
      where
      open First-difference D
      as-much : (b : Nat) → b + 0 ≤ b
      as-much zero    = tt
      as-much (suc b) = as-much b
