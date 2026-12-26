{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25P, closed cases with results written by hand: what a pair goes on with, and a record
-- that is used where it isn't good.
module CA25P.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Product using (pair)
open import CA23R.Routes using (tracing ; going-on)
open import CA23R.Serve using (Going)
open import CA24N.Reuse using (everything)
open import CA25P.Scoped

private variable
  A : Set

a b c d : ID
a = false ∷ false ∷ []
b = false ∷ true ∷ []
c = true ∷ false ∷ []
d = true ∷ true ∷ []

one-two five-six reads-b : Tree Nat
one-two  = choice a (ret 1) (ret 2)
five-six = choice b (ret 5) (ret 6)
reads-b  = choice b (ret 1) (ret 2)

size : Stream A → Nat
size (yield x s) = suc (size s)
size (done p)    = 0

------------------------------------------------------------------------
-- 1. One record serves two successes, and each pair has the decisions of its own way.

own-states : Joining.in-scope tracing 3 [] one-two five-six ≡
  yield (trace (1 , 5) ((b , false) ∷ (a , false) ∷ []) 1) (yield (trace (1 , 6) ((b , true) ∷ (a , false) ∷ []) 1)
  (yield (trace (2 , 5) ((b , false) ∷ (a , true) ∷ []) 1) (yield (trace (2 , 6) ((b , true) ∷ (a , true) ∷ []) 1) (done exhausted))))
own-states = refl

-- A client that reads both keys again gets what the pair has. It needs no fuel for that.
same-again : Nat × Nat → Tree (Nat × Nat)
same-again v = pair one-two five-six
read-again : Joining.in-scope (going-on same-again) 2 [] one-two five-six ≡ yield (1 , 5) (yield (1 , 6) (yield (2 , 5) (yield (2 , 6) (done exhausted))))
read-again = refl

-- Wrong: the client goes on with the success's decisions, without those of the second tree.
half-state : Going Nat Nat (Nat × Nat)
half-state m ε a b = going-on same-again m (rest ε) a b
  where
  rest : Decisions → Decisions
  rest []      = []
  rest (_ ∷ ε) = ε
half-is-wrong : size (Joining.in-scope half-state 3 [] one-two five-six) ≡ 8
half-is-wrong = refl

------------------------------------------------------------------------
-- 2. The key is decided by the first tree. The record in scope knows it.

shared-key : Joining.in-scope tracing 3 [] reads-b five-six ≡ yield (trace (1 , 5) ((b , false) ∷ []) 2) (yield (trace (2 , 6) ((b , true) ∷ []) 2) (done exhausted))
shared-key = refl

-- Wrong: nothing is noted, so the second success uses a record that doesn't know `b`.
nothing-noted : ID → Bool
nothing-noted _ = false
ignorant : Joining.joining (going-on ret) nothing-noted 3 [] reads-b five-six ≡ yield (1 , 5) (yield (2 , 5) (yield (2 , 6) (done exhausted)))
ignorant = refl
AnyNotes : Set
AnyNotes = (t u : Tree Nat) (n : Nat) → decode (Joining.joining (going-on ret) nothing-noted n [] t u) ≡ search n [] (pair t u >>=ᵀ ret)
notes-matter : AnyNotes → ⊥
notes-matter h with cong (λ o → few (answers o)) (h reads-b five-six 3)
  where
  few : List A → Nat
  few []       = 0
  few (_ ∷ xs) = suc (few xs)
... | ()

------------------------------------------------------------------------
-- 3. The first tree reads the common key at the start, or at the end. Late, each success has a
--    record of its own, and the answers are right all the same.

early late : Tree Nat
early = choice b (choice a (ret 1) (ret 2)) (choice a (ret 3) (ret 4))
late  = choice a (choice b (ret 1) (ret 2)) (choice b (ret 3) (ret 4))

both-places : (Joining.in-scope (going-on ret) 2 [] early five-six ≡ yield (1 , 5) (yield (2 , 5) (yield (3 , 6) (yield (4 , 6) (done exhausted)))))
            × (Joining.in-scope (going-on ret) 2 [] late  five-six ≡ yield (1 , 5) (yield (2 , 6) (yield (3 , 5) (yield (4 , 6) (done exhausted)))))
both-places = refl , refl

------------------------------------------------------------------------
-- 4. The spare fuel is the pair's, also from a record that was made with more of it.
--    The number 1 costs one unit, and 2 and 3 cost two.

dear-last : Tree Nat
dear-last = choice a (ret 1) (choice c (ret 2) (ret 3))
toss : Nat × Nat → Tree (Nat × Nat)
toss (x , y) = choice d (ret (x , y)) (ret (y , x))

last-unit : Joining.in-scope (going-on toss) 3 [] dear-last five-six ≡
  yield (1 , 5) (yield (5 , 1) (yield (1 , 6) (yield (6 , 1) (done cut))))
last-unit = refl
one-more : size (Joining.in-scope (going-on toss) 4 [] dear-last five-six) ≡ 12
one-more = refl

------------------------------------------------------------------------
-- 5. A client that always fails, with a cut and without

never : Nat × Nat → Tree Nat
never _ = fail
failing : (Joining.in-scope (going-on never) 3 [] dear-last five-six ≡ done exhausted) × (Joining.in-scope (going-on never) 2 [] dear-last five-six ≡ done cut)
failing = refl , refl

-- 6. The caller has decided the shared key.
decided-before : Joining.in-scope tracing 3 ((b , true) ∷ []) reads-b five-six ≡ yield (trace (2 , 6) ((b , true) ∷ []) 3) (done exhausted)
decided-before = refl

-- 7. Every decision noted, and none forgotten: records of their own are right too.
own-records : Joining.joining tracing everything 3 [] one-two five-six ≡ Joining.in-scope tracing 3 [] one-two five-six
own-records = refl
