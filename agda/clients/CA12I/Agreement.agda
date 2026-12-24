{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I, the theorem: with one descent for each choice the search returns the same
-- answers in the same order with the same status, for every tree and every fuel, so
-- after a cut too. By way of CA11B's copy of CA10D's search, from which it
-- differs in no state.
module CA12I.Agreement where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers using (Answers)
open import CA10C.Postponed using (postpone)
open import CA10D.Trie
open import CA11B.Strict using (strictly; strictᵗ; strictCᵗ)
open import CA10J.Agreement using (one-outcome)
open import CA10J.Linked
open import CA10J.RightFirst using (left-first)
open import CA10J.Searches using (Join; strict; waiting; waitingFrom; waitingFromC; trie)
open import CA12I.Descent
open import CA12I.Equations

private
  pair-up : {A B : Set} (f : A → A → B) {a b c d : A} → a ≡ b → c ≡ d → f a c ≡ f b d
  pair-up f refl refl = refl

-- From ANY state, not only from the empty one.
path-agrees  : {A : Set} (n : Nat) (t : Trie Bool) (x : Tree A) → pathFrom n t x ≡ strictᵗ n t x
path-agreesC : {A : Set} (i : ID) (t : Trie Bool) (d : Descent Bool) → Reads i t d → (n : Nat) (l r : Tree A)
             → pathFromC d n t l r ≡ strictCᵗ (at t i) n t i l r
path-agrees n t (ret _)        = refl
path-agrees n t (choice i l r) = path-agreesC i t (descend i t) (reads i t) n l r
path-agrees n t fail           = refl
path-agreesC i t (found false) e n l r = trans (path-agrees n t l) (cong (λ m → strictCᵗ m n t i l r) (sym e))
path-agreesC i t (found true)  e n l r = trans (path-agrees n t r) (cong (λ m → strictCᵗ m n t i l r) (sym e))
path-agreesC i t (open′ _) (e , _) zero    l r = cong (λ m → strictCᵗ m zero t i l r) (sym e)
path-agreesC i t (open′ p) (e , f) (suc n) l r =
  trans (pair-up strictly (trans (path-agrees n (fill p false) l) (cong (λ u → strictᵗ n u l) (f false)))
                      (trans (path-agrees n (fill p true) r) (cong (λ u → strictᵗ n u r) (f true))))
        (cong (λ m → strictCᵗ m (suc n) t i l r) (sym e))

path-waits  : {A : Set} (n : Nat) (t : Trie Bool) (x : Tree A) → pathWaits n t x ≡ waitingFrom n t x
path-waitsC : {A : Set} (i : ID) (t : Trie Bool) (d : Descent Bool) → Reads i t d → (n : Nat) (l r : Tree A)
            → pathWaitsC d n t l r ≡ waitingFromC (at t i) n t i l r
path-waits n t (ret _)        = refl
path-waits n t (choice i l r) = path-waitsC i t (descend i t) (reads i t) n l r
path-waits n t fail           = refl
path-waitsC i t (found false) e n l r = trans (path-waits n t l) (cong (λ m → waitingFromC m n t i l r) (sym e))
path-waitsC i t (found true)  e n l r = trans (path-waits n t r) (cong (λ m → waitingFromC m n t i l r) (sym e))
path-waitsC i t (open′ _) (e , _) zero    l r = cong (λ m → waitingFromC m zero t i l r) (sym e)
path-waitsC i t (open′ p) (e , f) (suc n) l r =
  trans (pair-up postpone (trans (path-waits n (fill p false) l) (cong (λ u → waitingFrom n u l) (f false)))
                          (trans (path-waits n (fill p true) r) (cong (λ u → waitingFrom n u r) (f true))))
        (cong (λ m → waitingFromC m (suc n) t i l r) (sym e))

-- The alternative, by way of the path.
twins-agree  : {A : Set} (n : Nat) (t : Trie Bool) (x : Tree A) → twinsFrom n t x ≡ pathFrom n t x
twins-agreeC : {A : Set} (d : Descent Bool) (n : Nat) (t : Trie Bool) (l r : Tree A)
             → twinsFromC (take-both false true d) n t l r ≡ pathFromC d n t l r
twins-agree n t (ret _)        = refl
twins-agree n t (choice i l r) = trans (cong (λ d → twinsFromC d n t l r) (same-twins false true i t)) (twins-agreeC (descend i t) n t l r)
twins-agree n t fail           = refl
twins-agreeC (found false) n       t l r = twins-agree n t l
twins-agreeC (found true)  n       t l r = twins-agree n t r
twins-agreeC (open′ p)     zero    t l r = refl
twins-agreeC (open′ p)     (suc n) t l r = pair-up strictly (twins-agree n (fill p false) l) (twins-agree n (fill p true) r)

twins-wait  : {A : Set} (n : Nat) (t : Trie Bool) (x : Tree A) → twinsWait n t x ≡ pathWaits n t x
twins-waitC : {A : Set} (d : Descent Bool) (n : Nat) (t : Trie Bool) (l r : Tree A)
            → twinsWaitC (take-both false true d) n t l r ≡ pathWaitsC d n t l r
twins-wait n t (ret _)        = refl
twins-wait n t (choice i l r) = trans (cong (λ d → twinsWaitC d n t l r) (same-twins false true i t)) (twins-waitC (descend i t) n t l r)
twins-wait n t fail           = refl
twins-waitC (found false) n       t l r = twins-wait n t l
twins-waitC (found true)  n       t l r = twins-wait n t r
twins-waitC (open′ p)     zero    t l r = refl
twins-waitC (open′ p)     (suc n) t l r = pair-up postpone (twins-wait n (fill p false) l) (twins-wait n (fill p true) r)

------------------------------------------------------------------------
-- The runtime's search is the reference

one-result : {A : Set} (w : Way) (j : Join) (n : Nat) (x : Tree A) → searchBy w j n x ≡ search n [] x
one-result inserts strict  n x = one-outcome trie strict n x
one-result inserts waiting n x = one-outcome trie waiting n x
one-result path    strict  n x = trans (path-agrees n leaf x) (one-outcome trie strict n x)
one-result path    waiting n x = trans (path-waits n leaf x) (one-outcome trie waiting n x)
one-result at-once strict  n x = trans (twins-agree n leaf x) (one-result path strict n x)
one-result at-once waiting n x = trans (twins-wait n leaf x) (one-result path waiting n x)

-- So a client's certificate is carried along as it is.
answers-by : (w : Way) (j : Join) (p : Linked) (n : Nat) → Answers {ty p} (source p) (searchBy w j n (shape p))
answers-by w j p n = subst (Answers {ty p} (source p)) (sym (one-result w j n (shape p))) (left-first p n)
