{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, how early two searches from their beginning can differ for one budget only.
--
--   `every-whole`   each `Whole` word is that of a search from its beginning, on both stores;
--   `not-before-2`  a difference for one budget only is at 2 or later, for any two searches;
--   `alone`         after any p that a search allows, an answer v moved by one transition is
--                   such a difference, at `length p + 2`. With p = [] that is 2;
--   `shown-by`, `hidden-from`  which requests show that pair, and
--   `cost-shown-by`, `cost-hidden-from`  which do if a reply says what it cost.
module CA27J.Earliest where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; Discrete)
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in)
open import CA19J.Runs using (≤-trans)
open import CA23C.Trace using (Trace; read; Shown; up-to)
open import CA24C.Observed using (notes)
open import CA25K.Probing using (look; look-counted; length)
open import CA25K.Reading
open import CA27J.Fresh
open import CA27J.Held using (starts-going)
open import CA27J.Pages using (two-then-one)
open import CA27J.Words

private variable
  A : Set

every-whole : (w : Word A) → Whole w → Σ Nat λ first → Σ (Tree A) λ t → (h : Keeping) (q : Nat) → notes h q (by-rounds-in h first t) ≡ up-to q (as-notes w)
every-whole []                      ()
every-whole (l ∷ [])                _       = 0 , (leaf-tree l , λ h → leaf-shows h l 0)
every-whole (just _ ∷ _ ∷ _)        ()
every-whole (nothing ∷ w@(_ ∷ _))   (l , f) = limit w , (tree-for w l f , λ h → fresh-shows h w l f)

------------------------------------------------------------------------
-- Pages that differ for one budget only

Alone : {h h′ : Keeping} → SessionIn h A → SessionIn h′ A → Nat → Set
Alone {h = h} {h′} x y b = (look h (b answers-within b) x ≡ look h′ (b answers-within b) y → ⊥)
                         × ((w : Nat) → (w ≡ b → ⊥) → look h (w answers-within w) x ≡ look h′ (w answers-within w) y)

not-before-2 : Discrete A → (h h′ : Keeping) (first first′ : Nat) (t t′ : Tree A) (b : Nat)
             → Alone {h = h} {h′} (by-rounds-in h first t) (by-rounds-in h′ first′ t′) b → 2 ≤ b
not-before-2 d h h′ first first′ t t′ zero          (n , _) = ⊥-elim (n (trans (at-0 h first t) (sym (at-0 h′ first′ t′))))
  where
  at-0 : (h : Keeping) (first : Nat) (t : Tree _) → look h (0 answers-within 0) (by-rounds-in h first t) ≡ ([] , cut)
  at-0 h first t = trans (look-is h 0 0 0 (by-rounds-in h first t) tt) (cong (λ t → shown-of (read 0 0 t)) (starts-going h first t))
not-before-2 d h h′ first first′ t t′ (suc zero)    (n , s) = ⊥-elim (n (two-then-one d h h′ first first′ t t′ (s 2 λ ())))
not-before-2 d h h′ first first′ t t′ (suc (suc b)) _       = tt

------------------------------------------------------------------------
-- The pairs, for any p and r. The search makes one transition, then p, and then v and none, or
-- none and v. So p is nothing to choose for the earliest.

module Pair (h h′ : Keeping) (p : Word A) (v : A) (r : Word A) (f : Fine 2 (sooner p v r)) where

  private
    long-sooner : (p : Word A) → 2 ≤ length (sooner p v r)
    long-sooner []          = tt
    long-sooner (_ ∷ [])    = tt
    long-sooner (_ ∷ _ ∷ _) = tt
    long-later : (p : Word A) → 2 ≤ length (later p v r)
    long-later []          = tt
    long-later (_ ∷ [])    = tt
    long-later (_ ∷ _ ∷ _) = tt

    f′ = later-fine 2 p v r f

    page-from : (h : Keeping) (k w : Nat) (u : Word A) (l : 2 ≤ length u) (g : Fine 2 u) → look h (k answers-within w) (fresh h u l g) ≡ page-of k w (nothing ∷ u)
    page-from h k w u l g = trans (look-is h w k w (fresh h u l g) (≤-refl w)) (trans (cong (λ t → shown-of (read k w t)) (fresh-shows h u l g w)) (page-short k w (as-notes (nothing ∷ u))))

    counted-from : (h : Keeping) (k w : Nat) (u : Word A) (l : 2 ≤ length u) (g : Fine 2 u) → look-counted h (k answers-within w) (fresh h u l g) ≡ counted-of k w (nothing ∷ u)
    counted-from h k w u l g = trans (look-counted-is h w k w (fresh h u l g) (≤-refl w)) (trans (cong (λ t → reply-of (read k w t)) (fresh-shows h u l g w)) (read-short k w (as-notes (nothing ∷ u))))

  search-sooner : SessionIn h A
  search-sooner = fresh h (sooner p v r) (long-sooner p) f
  search-later : SessionIn h′ A
  search-later = fresh h′ (later p v r) (long-later p) f′

  shown-by : (k w : Nat) → Exposes-at (r ≡ []) (nothing ∷ p) k w → look h (k answers-within w) search-sooner ≡ look h′ (k answers-within w) search-later → ⊥
  shown-by k w x e = page-shows v r (nothing ∷ p) k w (from-numbers (nothing ∷ p) k w x) (trans (sym (page-from h k w _ (long-sooner p) f)) (trans e (page-from h′ k w _ (long-later p) f′)))

  hidden-from : (k w : Nat) → (Exposes-at (r ≡ []) (nothing ∷ p) k w → ⊥) → look h (k answers-within w) search-sooner ≡ look h′ (k answers-within w) search-later
  hidden-from k w n = trans (page-from h k w _ (long-sooner p) f) (trans (page-hides v r (nothing ∷ p) k w λ x → n (in-numbers (nothing ∷ p) k w x)) (sym (page-from h′ k w _ (long-later p) f′)))

  cost-shown-by : (k w : Nat) → Exposes-at ⊤ (nothing ∷ p) k w → look-counted h (k answers-within w) search-sooner ≡ look-counted h′ (k answers-within w) search-later → ⊥
  cost-shown-by k w x e = cost-shows v r (nothing ∷ p) k w (from-numbers (nothing ∷ p) k w x) (trans (sym (counted-from h k w _ (long-sooner p) f)) (trans e (counted-from h′ k w _ (long-later p) f′)))

  cost-hidden-from : (k w : Nat) → (Exposes-at ⊤ (nothing ∷ p) k w → ⊥) → look-counted h (k answers-within w) search-sooner ≡ look-counted h′ (k answers-within w) search-later
  cost-hidden-from k w n = trans (counted-from h k w _ (long-sooner p) f) (trans (cost-hides v r (nothing ∷ p) k w λ x → n (in-numbers (nothing ∷ p) k w x)) (sym (counted-from h′ k w _ (long-later p) f′)))

  -- By pages for as many answers as transitions there is one budget, whatever r is.
  alone : Alone {h = h} {h′} search-sooner search-later (suc (suc (length p)))
  alone = shown-by b b (inl (refl , few p)) , λ w n → hidden-from w w (not-both w n)
    where
    b = suc (suc (length p))
    few : (p : Word A) → answers-in p ≤ suc (length p)
    few []            = tt
    few (nothing ∷ p) = ≤-trans (answers-in p) (suc (length p)) (suc (suc (length p))) (few p) (≤-suc (length p) (length p) (≤-refl (length p)))
    few (just _ ∷ p)  = few p
    fewer-than : (p : Word A) → suc (suc (suc (length p))) ≤ suc (answers-in p) → ⊥
    fewer-than []            ()
    fewer-than (nothing ∷ p) l = fewer-than p (≤-trans (suc (suc (length p))) (suc (suc (suc (length p)))) (answers-in p) (≤-suc (length p) (length p) (≤-refl (length p))) l)
    fewer-than (just _ ∷ p)  l = fewer-than p l
    not-both : (w : Nat) → (w ≡ b → ⊥) → Exposes-at (r ≡ []) (nothing ∷ p) w w → ⊥
    not-both w n (inl (e , _))              = n e
    not-both w n (inr (l , (refl , _)))     = fewer-than p l
