{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24I, closed cases with replies written by hand; two sessions that are wrong; and
-- two that are right and do more work, which only a count can tell.
module CA24I.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA19B.Plan
open import CA19B.Controls using (a ; b ; contrary ; sevens)
open import CA23G.Cursor
open import CA23G.Reader using (At ; charges) renaming (shown to at-shown ; after to at-after ; start-reading to start-at-first ; ends to all-ends)
open import CA23G.Right using (gives-search ; ends-right)
open import CA23G.Controls using (twice-turned ; nobody-sees)
open import CA24I.Session
open import CA24I.Right

private variable
  A : Set

------------------------------------------------------------------------
-- 1. `sevens` has two blocks. The first costs one unit of fuel, the second two, with two rows.

-- One page after the other, the status twice in between, and a page beyond the end
in-turns : served 2 [] (sevens a b) (a-page 1 ∷ the-status ∷ the-status ∷ a-page 1 ∷ a-page 5 ∷ a-page 5 ∷ the-status ∷ [])
         ≡ these (7 ∷ []) ∷ it-is exhausted ∷ it-is exhausted ∷ these (7 ∷ []) ∷ these (7 ∷ []) ∷ these [] ∷ it-is exhausted ∷ []
in-turns = refl

-- The status is that of the whole, also if the answers so far were all paid.
cut-ahead : served 1 [] (sevens a b) (a-page 1 ∷ the-status ∷ a-page 1 ∷ the-status ∷ []) ≡ these (7 ∷ []) ∷ it-is cut ∷ these [] ∷ it-is cut ∷ []
cut-ahead = refl

-- First the status, and then the pages. An empty page changes nothing.
status-first : served 2 [] (sevens a b) (the-status ∷ a-page 0 ∷ a-page 2 ∷ a-page 2 ∷ []) ≡ it-is exhausted ∷ these [] ∷ these (7 ∷ 7 ∷ []) ∷ these (7 ∷ []) ∷ []
status-first = refl

-- The first block isn't paid, and the conditions of the second can't hold.
behind-a-cut : Plan Nat
behind-a-cut = split a (block 1 (b , tt) [] λ _ → 7) (block 0 tt [] λ _ → 8)

cut-then-paid : served 1 [] behind-a-cut (the-status ∷ a-page 5 ∷ the-status ∷ []) ≡ it-is cut ∷ these (8 ∷ []) ∷ it-is cut ∷ []
cut-then-paid = refl

refuted : served 1 [] (block 1 (a , tt) contrary λ _ → 7) (the-status ∷ a-page 1 ∷ the-status ∷ []) ≡ it-is exhausted ∷ these [] ∷ it-is exhausted ∷ []
refuted = refl

-- What the session holds after the status: both blocks are priced and none is solved.
holds : snd (ask-status 2 [] (open-session (sevens a b)))
      ≡ session before exhausted (ready (branch ((a , false) ∷ []) 0 tt [] λ _ → 7) ((a , false) ∷ [])
                               ∷ ready (branch ((a , true) ∷ []) 1 (b , tt) [] λ _ → 7) ((a , true) ∷ []) ∷ []) []
holds = refl

------------------------------------------------------------------------
-- 2. Two wrong sessions

-- The status of the blocks that were priced so far
so-far : Session {A} → Status
so-far (session _ s _ _) = s

so-far-wrong : (so-far (snd (page 1 [] 1 (open-session (sevens a b)))) ≡ exhausted) × (fst (ask-status 1 [] (snd (page 1 [] 1 (open-session (sevens a b))))) ≡ cut)
so-far-wrong = refl , refl

-- The priced blocks aren't kept.
forgets-paid : Session {A} → Session {A}
forgets-paid (session p s rs βs) = session p s [] βs

forgets-wrong : (fst (page 2 [] 5 (forgets-paid (snd (ask-status 2 [] (open-session (sevens a b)))))) ≡ [])
              × (fst (page 2 [] 5 (snd (ask-status 2 [] (open-session (sevens a b))))) ≡ 7 ∷ 7 ∷ 7 ∷ [])
forgets-wrong = refl , refl

------------------------------------------------------------------------
-- 3. CA23G's reader with nothing added. A page is gone through once for its answers and
-- once for the place behind it, and each status prices all blocks.

module _ (f : Nat) (δ : Decisions) (p : Plan A) where

  goes-twice : List Request → Maybe (At {A} f δ) → List (Reply A)
  goes-twice []                m = []
  goes-twice (a-page q ∷ rs)   m = these (ask (at-shown f δ) (at-after f δ) q m) ∷ goes-twice rs (later-on (at-shown f δ) (at-after f δ) q m)
  goes-twice (the-status ∷ rs) m = it-is (all-ends f δ p) ∷ goes-twice rs m

  twice-served : List Request → List (Reply A)
  twice-served rs = goes-twice rs (start-at-first f δ p)

  private
    two : {x y : Reply A} {xs ys : List (Reply A)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    two refl refl = refl

  goes-twice-right : (rs : List Request) (m : Maybe (At f δ)) (xs : List A) → Gives (at-shown f δ) (at-after f δ) m xs → goes-twice rs m ≡ expected xs (status (search f δ (tree p))) rs
  goes-twice-right []                m xs g = refl
  goes-twice-right (a-page q ∷ rs)   m xs g = two (cong these (ask-firsts q m xs g)) (goes-twice-right rs _ (without q xs) (goes-on q m xs g))
  goes-twice-right (the-status ∷ rs) m xs g = two (cong it-is (ends-right f δ p)) (goes-twice-right rs m xs g)

  twice-right : (rs : List Request) → twice-served rs ≡ expected (answers (search f δ (tree p))) (status (search f δ (tree p))) rs
  twice-right rs = goes-twice-right rs (start-at-first f δ p) _ (gives-search f δ p)

-- CA19B's list, turned round twice before anything is served: every row is made.
module _ (f : Nat) (δ : Decisions) (p : Plan A) where

  all-made : List Request → List (Reply A)
  all-made = expected (twice-turned (answers (from-store f δ p))) (status (from-store f δ p))

  first-the-same : (q : Nat) → firsts q (twice-turned (answers (from-store f δ p))) ≡ firsts q (answers (from-store f δ p))
  first-the-same q = nobody-sees q (answers (from-store f δ p))
