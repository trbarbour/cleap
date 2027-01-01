{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, what the four kinds of beginnings say of trees and their searches.
--
--   `is-right`    what `kind-of` says holds for all trees that fit, for which there have to be answers at all;
--   `a-near-tree` if the search of some tree goes on, that of some tree that fits ends after just three more.
module CA38M.Kinds where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Tree ; _≤_ ; ≤-refl ; ≤-suc)
open import Agda.Builtin.Nat using (_<_)
open import CA33M.Lengths using (is-below)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Fits
open import CA38M.Gap
open import CA38M.Kind

module _ {A : Set} (first : Nat) where

  -- What a kind says of the trees that fit
  Says : Trace → Kind → Set
  Says seen impossible = (t : Tree A) → Seen first seen t → ⊥
  Says seen over       = (Σ (Tree A) (Fits first seen 0)) × ((r : Nat) (t : Tree A) → Fits first seen r t → r ≡ 0)
  Says seen (both m)   = (m ≤ 3) × ((Σ (Tree A) (Fits first seen 0)) × (((r : Nat) → m ≤ suc r → Σ (Tree A) (Fits first seen (suc r))) × ((r : Nat) (t : Tree A) → Fits first seen (suc r) t → m ≤ suc r)))
  Says seen (later m)  = (m ≤ 2) × (((t : Tree A) → Fits first seen 0 t → ⊥) × (((r : Nat) → m ≤ suc r → Σ (Tree A) (Fits first seen (suc r))) × ((r : Nat) (t : Tree A) → Fits first seen (suc r) t → m ≤ suc r)))

  private
    no : true ≡ false → ⊥
    no ()

    below-is : (m r : Nat) → m ≤ r → (m < suc r) ≡ true
    below-is zero    r       p = refl
    below-is (suc m) (suc r) p = below-is m r p

  module _ (a : A) (b : Bool) (bs : Trace) where

    private
      seen = b ∷ bs

      is : (E : Ends-left) → possible first b bs ≡ E → (r : Nat) → can-end first seen r ≡ is-left E r
      is E e r = cong (λ E → is-left E r) e

      no-tree : (E : Ends-left) → possible first b bs ≡ E → (r : Nat) → is-left E r ≡ false → (t : Tree A) → Fits first seen r t → ⊥
      no-tree E e r n = refuted first seen r (trans (is E e r) n)

      a-tree : (E : Ends-left) → possible first b bs ≡ E → (r : Nat) → is-left E r ≡ true → Σ (Tree A) (Fits first seen r)
      a-tree E e r y = sound first a seen r (trans (is E e r) y)

      no-less : (h : Bool) (m : Nat) → possible first b bs ≡ ends h (just m) → (r : Nat) (t : Tree A) → Fits first seen (suc r) t → m ≤ suc r
      no-less h m e r t f = is-below m (suc (suc r)) (trans (sym (is (ends h (just m)) e (suc r))) (complete first seen (suc r) t f))

      all-more : (h : Bool) (m : Nat) → possible first b bs ≡ ends h (just m) → (r : Nat) → m ≤ suc r → Σ (Tree A) (Fits first seen (suc r))
      all-more h m e r p = a-tree (ends h (just m)) e (suc r) (below-is m (suc r) p)

      next-one : (m : Nat) → m ≤ suc m
      next-one m = ≤-suc m m (≤-refl m)

      -- Where there is no credit there is no tree.
      no-credit : possible first b bs ≡ ends false nothing → credit first 0 [] seen [] ≡ nothing
      no-credit e with possible first b bs
      no-credit e  | ends false nothing = refl
      no-credit () | ends true nothing
      no-credit () | ends true (just _)
      no-credit () | ends false (just _)

    is-right : Says seen (kind-of first b bs)
    is-right = by (possible first b bs) refl
      where
      by : (E : Ends-left) → possible first b bs ≡ E → Says seen (of-ends E)
      by (ends false nothing) e t f = credit-none first [] seen [] (no-credit e) t f
      by (ends true nothing) e = a-tree (ends true nothing) e 0 refl , none
        where
        none : (r : Nat) (t : Tree A) → Fits first seen r t → r ≡ 0
        none zero    t g = refl
        none (suc r) t g = ⊥-elim (no-tree (ends true nothing) e (suc r) refl t g)
      by (ends true (just m)) e = first-later first b bs true m e , (a-tree (ends true (just m)) e 0 refl , (all-more true m e , no-less true m e))
      by (ends false (just m)) e = is-below m 3 (trans (sym (is (ends false (just m)) e 2)) (gap-two first b bs m (trans (is (ends false (just m)) e (suc m)) (below-is m (suc m) (next-one m))) (is (ends false (just m)) e 0)))
        , (no-tree (ends false (just m)) e 0 refl , (all-more false m e , no-less false m e))

    -- Only the first limit and the replies count, and not how long the search went on.
    a-near-tree : (r : Nat) (t : Tree A) → Fits first seen (suc r) t → Σ (Tree A) (Fits first seen 3)
    a-near-tree r t f = sound first a seen 3 (gap first b bs r (complete first seen (suc r) t f))
