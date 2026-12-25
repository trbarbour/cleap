{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J: the four searches have one outcome, for every tree and every fuel, so
-- after a cut too. What was proved of the runtime's search holds of each: its
-- certificate, CA10F's closed form, and CA10E's laws about more fuel.
module CA10J.Agreement where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers using (Answers)
open import CA10C.Postponed using (same-search)
open import CA10D.Trie
open import CA10D.Agreement using (_≃_; start; left-successor; right-successor)
open import CA10E.Fuel using (stable)
import CA10F.Workload as W
open import CA10F.Closed using (expected; closed)
open import CA10J.Linked
open import CA10J.RightFirst using (left-first)
open import CA10J.Searches
open import CA11B.Reference using (strict-same; strictᵗ-same)

private
  both-sides : {A : Set} {a b c d : Outcome A} → a ≡ b → c ≡ d → join a c ≡ join b d
  both-sides refl refl = refl

waits  : {A : Set} (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (x : Tree A) → waitingFrom n t x ≡ search n δ x
waitsC : {A : Set} (m : Maybe Bool) (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (l r : Tree A)
       → waitingFromC m n t i l r ≡ searchC m n δ i l r
waits n s (ret v) = refl
waits n s fail    = refl
waits n {t} {δ} s (choice i l r) = trans (cong (λ m → waitingFromC m n t i l r) (s i)) (waitsC (decided i δ) n s i l r)
waitsC (just false) n       s i l r = waits n s l
waitsC (just true)  n       s i l r = waits n s r
waitsC nothing      zero    s i l r = refl
waitsC nothing      (suc n) s i l r = both-sides (waits n (left-successor s i) l) (waits n (right-successor s i) r)

one-outcome : {A : Set} (s : Store) (j : Join) (n : Nat) (t : Tree A) → searchBy s j n t ≡ search n [] t
one-outcome list strict  n t = strict-same n [] t
one-outcome list waiting n t = same-search n [] t
one-outcome trie strict  n t = strictᵗ-same n start t
one-outcome trie waiting n t = waits n start t

-- A client's certificate names no search, so it is carried along as it is.
answers-by : (s : Store) (j : Join) (p : Linked) (n : Nat) → Answers {ty p} (source p) (searchBy s j n (shape p))
answers-by s j p n = subst (Answers {ty p} (source p)) (sym (one-outcome s j n (shape p))) (left-first p n)

-- What each returns on the shared workload, for every number and every fuel.
closed-by : (s : Store) (j : Join) (f : W.Family) (n fuel : Nat) → searchBy s j fuel (W.tree f n) ≡ expected f n fuel
closed-by s j f n fuel = trans (one-outcome s j fuel (W.tree f n)) (closed f n fuel)

-- Two budgets, and two searches at once.
stable-by : {A : Set} (s s′ : Store) (j j′ : Join) (t : Tree A) (n m : Nat) → n ≤ m → Exhausted (status (searchBy s j n t))
          → searchBy s j n t ≡ searchBy s′ j′ m t
stable-by s s′ j j′ t n m p x = trans (one-outcome s j n t)
  (trans (stable [] t n m p (subst Exhausted (cong status (one-outcome s j n t)) x)) (sym (one-outcome s′ j′ m t)))
