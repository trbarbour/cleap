{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30T, the theorems: all ways give the successes of the search with the numbers that are
-- asked for, in their order. So a rule may choose any way that it can name, and what it looks at
-- can't change an answer.
module CA30T.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (covers)
open import CA22G.Exact using (_!_ ; mapped)
open import CA25F.Exact using (successes)
open import CA25F.Select using (Won)
open import CA27P.Blocks using (how-many)
open import CA29G.Exact using (route-exact)
open import CA29G.Route using (solved ; routed)
open import CA29H.Bounded using (exact)
open import CA30H.Exact using (batch-exact)
open import CA30P.Exact using (by-marks-exact)
open import CA30P.Shared using (once ; stopped)
open import CA30T.Switch

private
  map-same : {B C : Set} {g h : B → C} → ((b : B) → g b ≡ h b) → (bs : List B) → map g bs ≡ map h bs
  map-same e []       = refl
  map-same {h = h} e (b ∷ bs) = trans (cong (_∷ _) (e b)) (cong (h b ∷_) (map-same e bs))

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- The specification
  listed-successes : List Nat → List (Maybe (Won m A))
  listed-successes = map (successes m ws f δ (tree p) !_)

  -- Coverage is needed for the search only, and it is in that way itself.
  answers-exact : (w : Way (Allowed m ws δ f p)) (ks : List Nat) → answers m ws δ f p w ks ≡ listed-successes ks
  answers-exact (by-search c) ks = map-same (by-marks-exact once stopped exact m ws f δ (tree p) c) ks
  answers-exact one-by-one    ks = map-same (route-exact m ws δ f p) ks
  answers-exact together      ks = trans (batch-exact m ws δ f p (solved m ws δ f p) ks) (map-same (route-exact m ws δ f p) ks)

  -- Any two ways agree.
  ways-agree : (v w : Way (Allowed m ws δ f p)) (ks : List Nat) → answers m ws δ f p v ks ≡ answers m ws δ f p w ks
  ways-agree v w ks = trans (answers-exact v ks) (sym (answers-exact w ks))

  switched-exact : (u : Limits) (ks : List Nat) → switched u m ws δ f p ks ≡ listed-successes ks
  switched-exact u ks = answers-exact (two-way u (how-many m (solved m ws δ f p)) ks) ks

  with-search-exact : (u : Limits) (c : Maybe (Allowed m ws δ f p)) (ks : List Nat) → with-search u m ws δ f p c ks ≡ listed-successes ks
  with-search-exact u c ks = answers-exact (short (at-most (Limits.held u) (ends f δ (tree p))) c (two-way u (how-many m (solved m ws δ f p)) ks)) ks

  checked-exact : (u : Limits) (ks : List Nat) → checked u m ws δ f p ks ≡ listed-successes ks
  checked-exact u ks = with-search-exact u (mapped (covers m ws δ p) (asks-only m ws δ p)) ks

------------------------------------------------------------------------
-- What the rule leaves out. A number past the end, wherever it stands, doesn't change the choice.

extent-of-miss : (rows : Nat) (e : Extent) (ks ls : List Nat) (k : Nat) → (k < rows) ≡ false → extent-of rows e (ks ++ k ∷ ls) ≡ extent-of rows e (ks ++ ls)
extent-of-miss rows e []       ls k h = cong (λ b → extent-of rows (counted-in b k e) ls) h
extent-of-miss rows e (j ∷ ks) ls k h = extent-of-miss rows (counted-in (j < rows) j e) ks ls k h

miss-ignored : {C : Set} (u : Limits) (rows : Nat) (ks ls : List Nat) (k : Nat) → (k < rows) ≡ false → two-way {C} u rows (ks ++ k ∷ ls) ≡ two-way u rows (ks ++ ls)
miss-ignored u rows ks ls k h = cong (λ e → either-way (close u rows e)) (extent-of-miss rows nobody-yet ks ls k h)

-- `at-most` is what its name says: it is true just for lists of at most that many.
length : {X : Set} → List X → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

at-most-is : {X : Set} (n : Nat) (xs : List X) → at-most n xs ≡ (length xs < suc n)
at-most-is n       []       = refl
at-most-is zero    (x ∷ xs) = none (length xs)
  where
  none : (k : Nat) → false ≡ (k < 0)
  none zero    = refl
  none (suc k) = refl
at-most-is (suc n) (x ∷ xs) = at-most-is n xs
