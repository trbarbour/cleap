{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A: a model of the work, with proofs about the model. A trace is the stream with a mark at each node of
-- the tree that the walk enters. That the compiled program does this work isn't proved: agda/ca13a/stream.py counts.
module CA13A.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA10D.Workloads using (length)
import CA13A.Stream as S

data Trace (A : Set) : Set where
  enter : Trace A → Trace A
  yield : A → Trace A → Trace A
  done  : Status → Trace A

traced  : {A : Set} → Nat → Decisions → Tree A → Status → (Status → Trace A) → Trace A
tracedC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Status → (Status → Trace A) → Trace A
traced n δ (ret v)        p k = enter (yield v (k p))
traced n δ (choice i l r) p k = enter (tracedC (decided i δ) n δ i l r p k)
traced n δ fail           p k = enter (k p)
tracedC (just false) n       δ i l r p k = traced n δ l p k
tracedC (just true)  n       δ i l r p k = traced n δ r p k
tracedC nothing      zero    δ i l r p k = k cut
tracedC nothing      (suc n) δ i l r p k =
  traced n ((i , false) ∷ δ) l p (λ q → traced n ((i , true) ∷ δ) r q k)

trace : {A : Set} → Nat → Tree A → Trace A
trace n t = traced n [] t exhausted done

-- Without its marks a trace is the stream, so the marks are put on the right program.
erase : {A : Set} → Trace A → S.Stream A
erase (enter s)   = erase s
erase (yield v s) = S.yield v (erase s)
erase (done p)    = S.done p

erased  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) (p : Status) {k : Status → Trace A} {k′ : Status → S.Stream A}
        → ((q : Status) → erase (k q) ≡ k′ q) → erase (traced n δ t p k) ≡ S.walk n δ t p k′
erasedC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : Status) {k : Status → Trace A} {k′ : Status → S.Stream A}
        → ((q : Status) → erase (k q) ≡ k′ q) → erase (tracedC m n δ i l r p k) ≡ S.walkC m n δ i l r p k′
erased n δ (ret v)        p same = cong (S.yield v) (same p)
erased n δ (choice i l r) p same = erasedC (decided i δ) n δ i l r p same
erased n δ fail           p same = same p
erasedC (just false) n       δ i l r p same = erased n δ l p same
erasedC (just true)  n       δ i l r p same = erased n δ r p same
erasedC nothing      zero    δ i l r p same = same cut
erasedC nothing      (suc n) δ i l r p same = erased n _ l p (λ q → erased n _ r q same)

trace-same : {A : Set} (n : Nat) (t : Tree A) → erase (trace n t) ≡ S.stream n t
trace-same n t = erased n [] t exhausted (λ q → refl)

------------------------------------------------------------------------
-- What a demand enters

-- All nodes that the search reaches with this fuel.
whole  : {A : Set} → Nat → Decisions → Tree A → Nat
wholeC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
whole n δ (ret _)        = 1
whole n δ fail           = 1
whole n δ (choice i l r) = suc (wholeC (decided i δ) n δ i l r)
wholeC (just false) n       δ i l r = whole n δ l
wholeC (just true)  n       δ i l r = whole n δ r
wholeC nothing      zero    δ i l r = 0
wholeC nothing      (suc n) δ i l r = whole n ((i , false) ∷ δ) l + whole n ((i , true) ∷ δ) r

to-end : {A : Set} → Trace A → Nat
to-end (enter s)   = suc (to-end s)
to-end (yield _ s) = to-end s
to-end (done _)    = 0

to-answer : {A : Set} → Trace A → Nat
to-answer (enter s)   = suc (to-answer s)
to-answer (yield _ _) = 0
to-answer (done _)    = 0

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  ends  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) (p : Status) (k : Status → Trace A) (c : Nat)
        → ((q : Status) → to-end (k q) ≡ c) → to-end (traced n δ t p k) ≡ whole n δ t + c
  endsC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : Status) (k : Status → Trace A) (c : Nat)
        → ((q : Status) → to-end (k q) ≡ c) → to-end (tracedC m n δ i l r p k) ≡ wholeC m n δ i l r + c
  ends n δ (ret v)        p k c e = cong suc (e p)
  ends n δ (choice i l r) p k c e = cong suc (endsC (decided i δ) n δ i l r p k c e)
  ends n δ fail           p k c e = cong suc (e p)
  endsC (just false) n       δ i l r p k c e = ends n δ l p k c e
  endsC (just true)  n       δ i l r p k c e = ends n δ r p k c e
  endsC nothing      zero    δ i l r p k c e = e cut
  endsC nothing      (suc n) δ i l r p k c e =
    trans (ends n _ l p _ (whole n _ r + c) (λ q → ends n _ r q k c e)) (sym (+-assoc (whole n _ l) (whole n _ r) c))

-- THE PRICE OF ASKING FOR THE STATUS FIRST: every node, for every tree and every fuel, also when the first node
-- on the left is a cut. The type leaves no other way, since the status stands behind the answers.
status-enters-all : {A : Set} (n : Nat) (t : Tree A) → to-end (trace n t) ≡ whole n [] t
status-enters-all n t = trans (ends n [] t exhausted done 0 (λ q → refl)) (+-zero (whole n [] t))

-- What the status of an outcome needs, with a `join` that waits: nothing on the right of a cut.
unless-cut : Status → Nat → Nat
unless-cut exhausted n = n
unless-cut cut       n = 0

for-status  : {A : Set} → Nat → Decisions → Tree A → Nat
for-statusC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
for-status n δ (ret _)        = 1
for-status n δ fail           = 1
for-status n δ (choice i l r) = suc (for-statusC (decided i δ) n δ i l r)
for-statusC (just false) n       δ i l r = for-status n δ l
for-statusC (just true)  n       δ i l r = for-status n δ r
for-statusC nothing      zero    δ i l r = 0
for-statusC nothing      (suc n) δ i l r =
  for-status n ((i , false) ∷ δ) l
    + unless-cut (status (search n ((i , false) ∷ δ) l)) (for-status n ((i , true) ∷ δ) r)

-- Beside a cut on the left, whatever stands on the right costs the outcome's status nothing, and the stream's all.
apart : {A : Set} (n : Nat) (i : ID) (l r : Tree A) → status (search n ((i , false) ∷ []) l) ≡ cut
      → (for-status (suc n) [] (choice i l r) ≡ suc (for-status n ((i , false) ∷ []) l))
        × (to-end (trace (suc n) (choice i l r)) ≡ suc (whole n ((i , false) ∷ []) l + whole n ((i , true) ∷ []) r))
apart n i l r is-cut = outcome's , status-enters-all (suc n) (choice i l r)
  where
  outcome's : for-status (suc n) [] (choice i l r) ≡ suc (for-status n ((i , false) ∷ []) l)
  outcome's rewrite is-cut = cong suc (+-zero _)

------------------------------------------------------------------------
-- What appending does over again: how many answers it takes off one stream and puts on another. The walk makes each
-- answer once, wherever it stands.

handled  : {A : Set} → Nat → Decisions → Tree A → Nat
handledC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
handled n δ (ret _)        = 0
handled n δ fail           = 0
handled n δ (choice i l r) = handledC (decided i δ) n δ i l r
handledC (just false) n       δ i l r = handled n δ l
handledC (just true)  n       δ i l r = handled n δ r
handledC nothing      zero    δ i l r = 0
handledC nothing      (suc n) δ i l r =
  (handled n ((i , false) ∷ δ) l + handled n ((i , true) ∷ δ) r)
    + (length (answers (search n ((i , false) ∷ δ) l))
        + again (status (search n ((i , false) ∷ δ) l)) (length (answers (search n ((i , true) ∷ δ) r))))
  where
  again : Status → Nat → Nat
  again exhausted _ = 0
  again cut       a = a
