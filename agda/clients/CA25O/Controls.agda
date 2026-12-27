{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25O, closed cases with results written by hand: what is asked for before the first
-- answer, by CA23R's client and by this one, and wrong ways to wait.
module CA25O.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (Trace ; trace)
open import CA23R.Routes using (Check ; no-check ; one-check ; each-time ; tracing ; going-on)
open import CA23R.Serve using (module Engine)
open import CA23R.Streams using (each)
open import CA25O.Client
open import CA25O.Delay

a b c d : ID
a = false ∷ false ∷ []
b = false ∷ true ∷ []
c = true ∷ false ∷ []
d = true ∷ true ∷ []

checks : (Check → Set) → Set
checks P = P no-check × (P one-check × P each-time)

------------------------------------------------------------------------
-- 1. The review's example: two first successes, one second number, and a search that goes on only
--    from the first number 1.

zero-one five : Tree Nat
zero-one = choice a (ret 0) (ret 1)
five     = ret 5

from-one : Nat × Nat → Tree Nat
from-one (suc zero , y) = ret (1 + y)
from-one _              = fail

open Delayed (going-on from-one) using (noted ; noted-first ; delaying)

-- CA23R asks and uses its record before anybody has seen an answer.
too-early : noted-first (λ _ → true) 3 [] zero-one five five ≡ yield asks (yield uses (yield (answer 6) (done exhausted)))
too-early = refl
not-quiet : Quiet (noted-first (λ _ → true) 3 [] zero-one five five) → ⊥
not-quiet ()
waits : noted always (λ _ → true) 3 [] zero-one five five ≡ yield (answer 6) (done exhausted)
waits = refl

-- After an answer the record is used as before: there are four first numbers here.
up-to-three : Tree Nat
up-to-three = choice a (ret 0) (choice b (ret 1) (choice c (ret 2) (ret 3)))
from-odd : Nat × Nat → Tree Nat
from-odd (1 , y) = ret (1 + y)
from-odd (3 , y) = ret (3 + y)
from-odd _       = fail

afterwards : Delayed.noted (going-on from-odd) always (λ _ → true) 3 [] up-to-three five five
           ≡ yield (answer 6) (yield asks (yield uses (yield asks (yield uses (yield (answer 8) (done exhausted))))))
afterwards = refl
afterwards-first : Delayed.noted-first (going-on from-odd) (λ _ → true) 3 [] up-to-three five five
                 ≡ yield asks (yield uses (yield (answer 6) (yield asks (yield uses (yield asks (yield uses (yield (answer 8) (done exhausted))))))))
afterwards-first = refl

------------------------------------------------------------------------
-- 2. The first search of the second tree fails, not the client. Both numbers read `b`.

reads-b not-false : Tree Nat
reads-b   = choice b (ret 0) (ret 1)
not-false = choice b fail (choice a (ret 5) (ret 6))

own-decisions : checks λ r → Delayed.unknown tracing always r 2 [] reads-b not-false
              ≡ yield (trace (1 , 5) ((a , false) ∷ (b , true) ∷ []) 0) (yield (trace (1 , 6) ((a , true) ∷ (b , true) ∷ []) 0) (done exhausted))
own-decisions = refl , refl , refl
no-answer-below : (Delayed.noted-first tracing (λ _ → false) 2 [] reads-b not-false not-false ≡ yield asks (yield (answer (trace (1 , 5) ((a , false) ∷ (b , true) ∷ []) 0)) (yield (answer (trace (1 , 6) ((a , true) ∷ (b , true) ∷ []) 0)) (done exhausted))))
                × (Delayed.noted tracing always (λ _ → false) 2 [] reads-b not-false not-false ≡ yield (answer (trace (1 , 5) ((a , false) ∷ (b , true) ∷ []) 0)) (yield (answer (trace (1 , 6) ((a , true) ∷ (b , true) ∷ []) 0)) (done exhausted)))
no-answer-below = refl , refl

------------------------------------------------------------------------
-- 3. A cut before any answer isn't lost. With one unit the way over `d` ends early.

early-cut : Tree Nat
early-cut = choice a (choice d (ret 8) (ret 9)) (ret 1)

cut-first : checks λ r → Delayed.unknown (going-on from-one) always r 1 [] early-cut five ≡ yield 6 (done cut)
cut-first = refl , refl , refl
-- The cut may also be the client's own: it can't go on from 0, and then nothing else comes.
from-zero : Nat × Nat → Tree Nat
from-zero (zero , y) = choice c (ret y) (ret y)
from-zero _          = fail
cut-alone : checks λ r → Delayed.unknown (going-on from-zero) always r 1 [] zero-one five ≡ done cut
cut-alone = refl , refl , refl
no-answer-at-all : checks λ r → Delayed.unknown (going-on from-zero) always r 9 [] (ret 1) five ≡ done exhausted
no-answer-at-all = refl , refl , refl

-- Wrong: a success without an answer is forgotten, and its cut with it.
forgetful : {X C : Set} → Way X C → Way X C → Stream X → Status → Stream C
forgetful plain others (done s)    p = done (both p s)
forgetful plain others (yield x s) p = go (plain x p done)
  where
  go : Stream _ → Stream _
  go (yield c t) = yield c (CA13A.Agreement.onto exhausted t λ q → each others s q)
    where import CA13A.Agreement
  go (done q)    = forgetful plain others s p
Remembers : Set₁
Remembers = {X C : Set} (plain others : Way X C) (s : Stream X) (p : Status) → forgetful plain others s p ≡ waiting always plain others s p
cut-matters : Remembers → ⊥
cut-matters h with h {Nat} {Nat} (λ _ _ next → next cut) (λ _ _ next → next cut) (yield 0 (done exhausted)) exhausted
... | ()

------------------------------------------------------------------------
-- 4. Limited patience: after so many successes without an answer the client prepares all the same.

third-only : Nat × Nat → Tree Nat
third-only (2 , y) = ret (2 + y)
third-only _       = fail

patience : (Delayed.noted (going-on third-only) (only 2) (λ _ → true) 3 [] up-to-three five five ≡ yield asks (yield uses (yield (answer 7) (yield asks (yield uses (done exhausted))))))
         × ((Delayed.noted (going-on third-only) (only 3) (λ _ → true) 3 [] up-to-three five five ≡ yield (answer 7) (yield asks (yield uses (done exhausted))))
         × (Delayed.noted (going-on third-only) (only 1) (λ _ → true) 3 [] up-to-three five five ≡ Delayed.noted-first (going-on third-only) (λ _ → true) 3 [] up-to-three five five))
patience = refl , refl , refl
patience-same : (w : Patience) (r : Check) (n : Nat) → Delayed.unknown (going-on third-only) w r n [] up-to-three five ≡ Delayed.unknown (going-on third-only) always r n [] up-to-three five
patience-same w r n = trans (unknown-search w n [] up-to-three five r third-only) (sym (unknown-search always n [] up-to-three five r third-only))
  where open import Kics.Bag using (sym ; trans)
