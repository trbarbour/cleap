{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28J, the first transitions of a search with first limit 0, for each form of the
-- root. A leaf is over after one. A choice first waits for the next round, and then that
-- round begins, so its first two transitions give no answer, and two subtrees are left. The
-- third gives an answer just if the left side is one.
--
-- From then on the search is the one with first limit 1, one transition later
-- (`one-later`). So what holds of limit 1 holds here with one transition more.
module CA28J.Roots where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11F.Machine using (Item; item)
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in)
open import CA11J.RoundsStoresCertified using (opened-alike-in)
open import CA14G.Machine using (module Keep)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; trace; shows)
open import CA24C.Exact using (notes-alike)
open import CA24C.Observed using (notes)

private variable
  A : Set

-- A transition with this answer, or with none.
note : Maybe A → Trace A → Trace A
note nothing  t = silent t
note (just v) t = yields v t

-- The answer that a tree is.
answer-of : Tree A → Maybe A
answer-of (ret v)        = just v
answer-of (choice _ _ _) = nothing
answer-of fail           = nothing

data Root (A : Set) : Set where
  leaf   : Maybe A → Root A
  branch : ID → Tree A → Tree A → Root A

tree : Root A → Tree A
tree (leaf nothing)   = fail
tree (leaf (just v))  = ret v
tree (branch i l r)   = choice i l r

root-of : (t : Tree A) → Σ (Root A) λ s → tree s ≡ t
root-of (ret v)        = leaf (just v) , refl
root-of (choice i l r) = branch i l r , refl
root-of fail           = leaf nothing , refl

-- The search from its beginning, with first limit 0, on either store.
start : (h : Keeping) → Tree A → SessionIn h A
start h t = by-rounds-in h 0 t

module _ (h : Keeping) where

  private
    listed : (first : Nat) (t : Tree A) (q : Nat) → notes h q (by-rounds-in h first t) ≡ trace q (by-rounds first t)
    listed first t q = notes-alike h q _ _ (opened-alike-in h first t)

    -- One transition at the left side, while the right one waits.
    first-of : (δ : Decisions) (l : Tree A) (x : Item A) → trace 1 (session (item 0 δ l ∷ x ∷ []) []) ≡ note (answer-of l) going
    first-of δ (ret v)        x = refl
    first-of δ fail           x = refl
    first-of δ (choice i l r) x = by (decided i δ)
      where
      after : List _ × Session _ → Trace _
      after (vs , y) = add vs (trace 0 y)
      by : (d : Maybe Bool) → after (paused (Keep.search′ 0 (Keep.advanceC d [] [] 0 δ i l r (x ∷ [])))) ≡ silent going
      by nothing      = refl
      by (just false) = refl
      by (just true)  = refl

  notes-0 : (t : Tree A) → notes h 0 (start h t) ≡ going
  notes-0 t = trans (listed 0 t 0) refl

  leaf-notes : (l : Maybe A) (q : Nat) → notes h (suc q) (start h (tree (leaf l))) ≡ note l ended
  leaf-notes nothing  q = listed 0 fail (suc q)
  leaf-notes (just v) q = listed 0 (ret v) (suc q)

  module _ (i : ID) (l r : Tree A) where

    -- First limit 0 is first limit 1, one transition later.
    one-later : (q : Nat) → notes h (suc q) (start h (choice i l r)) ≡ silent (notes h q (by-rounds-in h 1 (choice i l r)))
    one-later q = trans (listed 0 (choice i l r) (suc q)) (trans (by q) (cong silent (sym (listed 1 (choice i l r) q))))
      where
      by : (q : Nat) → trace (suc q) (by-rounds 0 (choice i l r)) ≡ silent (trace q (by-rounds 1 (choice i l r)))
      by zero    = refl
      by (suc q) = refl

    -- What is left after two transitions: both sides, without a limit to spare.
    both-sides : Session A
    both-sides = session (item 0 ((i , false) ∷ []) l ∷ item 0 ((i , true) ∷ []) r ∷ []) []

    after-two : (q : Nat) → notes h (suc (suc q)) (start h (choice i l r)) ≡ silent (silent (trace q both-sides))
    after-two q = listed 0 (choice i l r) (suc (suc q))

    notes-1 : notes h 1 (start h (choice i l r)) ≡ silent going
    notes-1 = listed 0 (choice i l r) 1

    notes-2 : notes h 2 (start h (choice i l r)) ≡ silent (silent going)
    notes-2 = after-two 0

    -- The third transition. The search isn't over then.
    notes-3 : notes h 3 (start h (choice i l r)) ≡ silent (silent (note (answer-of l) going))
    notes-3 = trans (after-two 1) (cong (λ t → silent (silent t)) (first-of _ l _))
