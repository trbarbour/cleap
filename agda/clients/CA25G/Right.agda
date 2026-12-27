{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G, for the user of CA24I: any plan, fuel, earlier decisions and finite schedule.
-- The replies are CA24I's, and the blocks that are priced are the first ones of the plan,
-- each once and in order. A second line of sessions from an old one starts again there.
module CA25G.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions ; _≤_ ; ≤-refl ; ≤-suc)
open import CA13D.General using (steps ; size)
open import CA14C.Program using (map)
open import CA19B.Plan
open import CA24I.Session
open import CA25G.Marked
open import CA25G.Once

------------------------------------------------------------------------
-- The marks of a plan

private
  heads : {B : Set} {x y : B} {xs ys : List B} → x ∷ xs ≡ y ∷ ys → x ≡ y
  heads {x = x} = cong first
    where
    first : List _ → _
    first []       = x
    first (z ∷ zs) = z

  tails : {B : Set} {x y : B} {xs ys : List B} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
  tails = cong rest
    where
    rest : List _ → List _
    rest []       = []
    rest (z ∷ zs) = zs

  marks-off : {B : Set} (n : Nat) (βs : List B) → map snd (number-from n βs) ≡ βs
  marks-off n []       = refl
  marks-off n (β ∷ βs) = cong (β ∷_) (marks-off (suc n) βs)

  marks-of : {B : Set} (n : Nat) (βs : List B) → map fst (number-from n βs) ≡ steps n (size βs)
  marks-of n []       = refl
  marks-of n (β ∷ βs) = cong (n ∷_) (marks-of (suc n) βs)

  -- The first part of 0, 1, 2 and so on is a list of the same kind.
  first-steps : (a n : Nat) (is js : List Nat) → is ++ js ≡ steps a n → (is ≡ steps a (size is)) × (size is ≤ n)
  first-steps a n       []       js e  = refl , tt
  first-steps a zero    (i ∷ is) js ()
  first-steps a (suc n) (i ∷ is) js e  = by (heads e) (first-steps (suc a) n is js (tails e))
    where
    by : i ≡ a → (is ≡ steps (suc a) (size is)) × (size is ≤ n) → (i ∷ is ≡ steps a (suc (size is))) × (suc (size is) ≤ suc n)
    by refl (e′ , l) = cong (a ∷_) e′ , l

  -- How often a number is in a list
  one-if : (i j : Nat) → Nat
  one-if zero    zero    = 1
  one-if zero    (suc j) = 0
  one-if (suc i) zero    = 0
  one-if (suc i) (suc j) = one-if i j

occurs : Nat → List Nat → Nat
occurs i []       = 0
occurs i (j ∷ js) = one-if i j + occurs i js

private
  not-below : (i a n : Nat) → suc i ≤ a → occurs i (steps a n) ≡ 0
  not-below i a zero    l = refl
  not-below i a (suc n) l = trans (cong (_+ occurs i (steps (suc a) n)) (other i a l)) (not-below i (suc a) n (≤-suc (suc i) a l))
    where
    other : (i a : Nat) → suc i ≤ a → one-if i a ≡ 0
    other zero    (suc a) l = refl
    other (suc i) (suc a) l = other i a l

  once-in-steps : (i a n : Nat) → occurs i (steps a n) ≤ 1
  once-in-steps i a zero    = tt
  once-in-steps i a (suc n) = by (compare i a)
    where
    same : (a : Nat) → one-if a a ≡ 1
    same zero    = refl
    same (suc a) = same a
    compare : (i a : Nat) → (i ≡ a) ⊎ (one-if i a ≡ 0)
    compare zero    zero    = inl refl
    compare zero    (suc a) = inr refl
    compare (suc i) zero    = inr refl
    compare (suc i) (suc a) = up (compare i a)
      where
      up : (i ≡ a) ⊎ (one-if i a ≡ 0) → (suc i ≡ suc a) ⊎ (one-if i a ≡ 0)
      up (inl e) = inl (cong suc e)
      up (inr e) = inr e
    by : (i ≡ a) ⊎ (one-if i a ≡ 0) → one-if i a + occurs i (steps (suc a) n) ≤ 1
    by (inl refl) rewrite same i | not-below i (suc i) n (≤-refl i) = tt
    by (inr e) rewrite e = once-in-steps i (suc a) n

------------------------------------------------------------------------
-- One line of sessions

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  opened-same : forget (open-marked p) ≡ open-session p
  opened-same = cong (session before _ []) (marks-off 0 (branches p))

  -- The marks change no reply.
  same-replies : (rs : List Request) → all-replies (run f δ rs (open-marked p)) ≡ served f δ p rs
  same-replies rs = trans (fst (erased f δ rs (open-marked p))) (cong (replies f δ rs) opened-same)

  priced-by : List Request → List Nat
  priced-by rs = all-notes (run f δ rs (open-marked p))

  -- The blocks that are priced are the first ones, from the left and without a gap.
  priced-first : (rs : List Request) → (priced-by rs ≡ steps 0 (size (priced-by rs))) × (size (priced-by rs) ≤ size (branches p))
  priced-first rs = first-steps 0 (size (branches p)) (priced-by rs) _ (trans (parted f δ rs (open-marked p)) (marks-of 0 (branches p)))

  -- No block twice
  priced-once : (rs : List Request) (i : Nat) → occurs i (priced-by rs) ≤ 1
  priced-once rs i rewrite fst (priced-first rs) = once-in-steps i 0 (size (priced-by rs))

  -- After a first question for the status and any other requests, the next one prices nothing.
  status-once : (earlier later : List Request) → let S = left (run f δ (the-status ∷ later) (left (run f δ earlier (open-marked p)))) in
                (fst (ask-status′ f δ S) ≡ []) × (snd (snd (ask-status′ f δ S)) ≡ S)
  status-once earlier later = known-quiet f δ _ (after-status f δ later _ (status-known f δ (left (run f δ earlier (open-marked p)))))

------------------------------------------------------------------------
-- Two lines from one session. Each prices the open blocks from the first one on, so the
-- shorter list is the beginning of the longer one: that much is done twice.

module _ {M A : Set} (f : Nat) (δ : Decisions) where

  Begins : List M → List M → Set
  Begins is js = Σ (List M) λ ks → is ++ ks ≡ js

  private
    either : (is js ks ls : List M) → is ++ ks ≡ js ++ ls → Begins is js ⊎ Begins js is
    either []       js       ks ls e = inl (js , refl)
    either (i ∷ is) []       ks ls e = inr (i ∷ is , refl)
    either (i ∷ is) (j ∷ js) ks ls e = by (heads e) (either is js ks ls (tails e))
      where
      by : i ≡ j → Begins is js ⊎ Begins js is → Begins (i ∷ is) (j ∷ js) ⊎ Begins (j ∷ js) (i ∷ is)
      by refl (inl (ks , e)) = inl (ks , cong (i ∷_) e)
      by refl (inr (ks , e)) = inr (ks , cong (i ∷_) e)

  forked : (rs qs : List Request) (S : Marked {M} {A}) → let is = all-notes (run f δ rs S) ; js = all-notes (run f δ qs S) in Begins is js ⊎ Begins js is
  forked rs qs S = either (all-notes (run f δ rs S)) (all-notes (run f δ qs S)) _ _ (trans (parted f δ rs S) (sym (parted f δ qs S)))
