{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J: CA10E's premises about two budgets, for the right-first search. They are
-- proved by its own recursion. That they hold of the left-first search doesn't give
-- them, and `Answers` at every budget doesn't either (CA10E.Controls).
module CA10J.Progress where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import CA10A.Answers
open import CA10B.Provider
open import CA10B.Reader
open import CA10B.Mirror using (same-status; mirror)
import CA10B.Link as B
open import CA10E.Budgets
open import CA10E.Fuel using (within; within-reads; persists; need; enough; needed)
open import CA10J.Linked
open import CA10J.RightFirst

------------------------------------------------------------------------
-- A certificate for each budget is one of CA10E's providers. This is the adapter that
-- REPORT-CA10E, section 4, left open. It says nothing about two budgets.

certified-provider : {τ : Ty} {e : Exp ∅ τ} (at : Nat → Outcome (Val τ)) → ((n : Nat) → Answers {τ} e (at n)) → Provider (_yields_ {τ} e)
certified-provider at a = record
  { at       = at
  ; read     = λ n → founded (a n)
  ; distinct = λ n → once (a n)
  ; complete = λ n x d → position (a n) x d , position-founded (a n) x d
  }

leftwards rightwards : (p : Linked) → Provider (_yields_ {ty p} (source p))
leftwards  p = certified-provider (leftward p) (left-first p)
rightwards p = certified-provider (rightward p) (right-first p)

------------------------------------------------------------------------
-- More fuel: the old list is within the new one, in order, and keeps its derivations

withinᴿ  : {A : Set} (n m : Nat) → n ≤ m → (δ : Decisions) (t : Tree A) → Sub (answers (searchᴿ n δ t)) (answers (searchᴿ m δ t))
withinCᴿ : {A : Set} (d : Maybe Bool) (n m : Nat) → n ≤ m → (δ : Decisions) (i : ID) (l r : Tree A)
         → Sub (answers (searchCᴿ d n δ i l r)) (answers (searchCᴿ d m δ i l r))
withinᴿ n m p δ (ret w)        = take done
withinᴿ n m p δ (choice i l r) = withinCᴿ (decided i δ) n m p δ i l r
withinᴿ n m p δ fail           = done
withinCᴿ (just false) n       m       p δ i l r = withinᴿ n m p δ l
withinCᴿ (just true)  n       m       p δ i l r = withinᴿ n m p δ r
withinCᴿ nothing      zero    m       p δ i l r = none _
withinCᴿ nothing      (suc n) (suc m) p δ i l r = withinᴿ n m p ((i , true) ∷ δ) r ⊕ withinᴿ n m p ((i , false) ∷ δ) l

within-readsᴿ  : {A : Set} {v : A} (n m : Nat) (p : n ≤ m) (δ : Decisions) (t : Tree A) (x : v ∈ answers (searchᴿ n δ t))
               → readᴿ m δ t (place (withinᴿ n m p δ t) x) ≡ readᴿ n δ t x
within-readsCᴿ : {A : Set} {v : A} (d : Maybe Bool) (n m : Nat) (p : n ≤ m) (δ : Decisions) (i : ID) (l r : Tree A) (x : v ∈ answers (searchCᴿ d n δ i l r))
               → readCᴿ d m δ i l r (place (withinCᴿ d n m p δ i l r) x) ≡ readCᴿ d n δ i l r x
within-readsᴿ n m p δ (ret w)        (inl e) = refl
within-readsᴿ n m p δ (choice i l r) x = within-readsCᴿ (decided i δ) n m p δ i l r x
within-readsCᴿ (just false) n       m       p δ i l r x = within-readsᴿ n m p δ l x
within-readsCᴿ (just true)  n       m       p δ i l r x = within-readsᴿ n m p δ r x
within-readsCᴿ nothing      (suc n) (suc m) p δ i l r x =
  trans (cong (readJᴿ m δ i l r) (place-⊕ right-in left-in x)) (sides (∈-++⁻ (answers (searchᴿ n ((i , true) ∷ δ) r)) x))
  where
  right-in = withinᴿ n m p ((i , true) ∷ δ) r
  left-in  = withinᴿ n m p ((i , false) ∷ δ) l
  sides : (y : _ ⊎ _) → readJᴿ m δ i l r (either (place right-in) (place left-in) y) ≡ readJᴿ n δ i l r y
  sides (inl b) = cong inr (within-readsᴿ n m p _ r b)
  sides (inr a) = cong inl (within-readsᴿ n m p _ l a)

------------------------------------------------------------------------
-- All of CA10E's premises, for both searches and every linked program

module _ (p : Linked) where

  left-ordered : Ordered (leftwards p)
  left-ordered n m q = within n m q [] (shape p) , λ {v} x → cong (from (link p v)) (within-reads n m q [] (shape p) x)

  right-ordered : Ordered (rightwards p)
  right-ordered n m q = withinᴿ n m q [] (shape p) , λ {v} x → cong (from (link p v)) (within-readsᴿ n m q [] (shape p) x)

  left-persists : Persistent (leftwards p)
  left-persists = persists [] (shape p)

  -- Both searches have one status at every budget, and so one least budget too.
  right-persists : Persistent (rightwards p)
  right-persists n m q x = subst Exhausted (sym (same-status m [] (shape p)))
    (left-persists n m q (subst Exhausted (same-status n [] (shape p)) x))

  right-enough : (n : Nat) → need [] (shape p) ≤ n → Exhausted (status (rightward p n))
  right-enough n q = subst Exhausted (sym (same-status n [] (shape p))) (enough n [] (shape p) q)

  right-needed : (n : Nat) → Exhausted (status (rightward p n)) → need [] (shape p) ≤ n
  right-needed n x = needed n [] (shape p) (subst Exhausted (same-status n [] (shape p)) x)

  right-finishes : Finishes (rightwards p)
  right-finishes = need [] (shape p) , right-enough _ (≤-refl (need [] (shape p)))

  -- So an exhausted right-first result doesn't change any more.
  right-stable : (n m : Nat) → n ≤ m → Exhausted (status (rightward p n)) → rightward p n ≡ rightward p m
  right-stable = same-result (rightwards p) right-ordered right-persists

  module Rightward = Extension (rightwards p) (ordered→nested (rightwards p) right-ordered)

  -- Growing first and placing afterwards is placing at once: an occurrence that a cut
  -- left-first run returned has one place in the finished right-first run.
  one-place : (n m k : Nat) (q : n ≤ m) (y : Exhausted (status (rightward p k))) {v : Val (ty p)} (x : v ∈ answers (leftward p n))
            → placed p m k y (place (fst (left-ordered n m q)) x) ≡ placed p n k y x
  one-place n m k q y x = once (right-first p k) (placed p m k y (place (fst (left-ordered n m q)) x)) (placed p n k y x)
    (trans (placed-keeps p m k y (place (fst (left-ordered n m q)) x)) (trans (snd (left-ordered n m q) x) (sym (placed-keeps p n k y x))))

  -- And without exhaustion: at one budget the two searches return the same occurrences,
  -- also when both are cut. With more fuel on the right, the left ones are among them.
  across-one-budget : (n : Nat) {v : Val (ty p)} (x : v ∈ answers (leftward p n))
                    → founded (right-first p n) (to (mirror n [] (shape p)) x) ≡ founded (left-first p n) x
  across-one-budget n x = B.same-sourceᴿ {ty p} {source p} {shape p} (link p) n x

  across : (n m : Nat) → n ≤ m → {v : Val (ty p)} → v ∈ answers (leftward p n) → v ∈ answers (rightward p m)
  across n m q x = Rightward.extend n m q (to (mirror n [] (shape p)) x)

  across-keeps : (n m : Nat) (q : n ≤ m) {v : Val (ty p)} (x : v ∈ answers (leftward p n))
               → founded (right-first p m) (across n m q x) ≡ founded (left-first p n) x
  across-keeps n m q x = trans (Rightward.extend-reads n m q (to (mirror n [] (shape p)) x)) (across-one-budget n x)
