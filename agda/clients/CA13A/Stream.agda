{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A, the part that runs: the answers one at a time, and the status where the answers end. There is no
-- other place for the status, so nobody holds a status that is still to be computed while the answers are read. No
-- proof is here.
module CA13A.Stream where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Tree; ret; choice; fail; Status; exhausted; cut; both; Outcome; outcome)

-- An inductive type, so every stream ends.
data Stream (A : Set) : Set where
  yield : A → Stream A → Stream A
  done  : Status → Stream A

------------------------------------------------------------------------
-- By appending, side by side as the search is written

-- The same answers, and the end says `cut` whatever it said.
spoil : {A : Set} → Stream A → Stream A
spoil (yield v s) = yield v (spoil s)
spoil (done _)    = done cut

-- A cut on the left doesn't stop the answers of the right side. It is remembered for the end.
append : {A : Set} → Stream A → Stream A → Stream A
append (yield v s)      t = yield v (append s t)
append (done exhausted) t = t
append (done cut)       t = spoil t

appended  : {A : Set} → Nat → Decisions → Tree A → Stream A
appendedC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Stream A
appended n δ (ret v)        = yield v (done exhausted)
appended n δ (choice i l r) = appendedC (decided i δ) n δ i l r
appended n δ fail           = done exhausted
appendedC (just false) n       δ i l r = appended n δ l
appendedC (just true)  n       δ i l r = appended n δ r
appendedC nothing      zero    δ i l r = done cut
appendedC nothing      (suc n) δ i l r =
  append (appended n ((i , false) ∷ δ) l) (appended n ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- Without appending: `p` is the status of what lies to the left, and `k` goes on with what lies to the right. A node
-- of the tree is one step, whatever stands above it, and `p` is a finished status each time.

walk  : {A : Set} → Nat → Decisions → Tree A → Status → (Status → Stream A) → Stream A
walkC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Status → (Status → Stream A) → Stream A
walk n δ (ret v)        p k = yield v (k p)
walk n δ (choice i l r) p k = walkC (decided i δ) n δ i l r p k
walk n δ fail           p k = k p
walkC (just false) n       δ i l r p k = walk n δ l p k
walkC (just true)  n       δ i l r p k = walk n δ r p k
walkC nothing      zero    δ i l r p k = k cut
walkC nothing      (suc n) δ i l r p k =
  walk n ((i , false) ∷ δ) l p (λ q → walk n ((i , true) ∷ δ) r q k)

stream : {A : Set} → Nat → Tree A → Stream A
stream n t = walk n [] t exhausted done

------------------------------------------------------------------------
-- Clients

-- A summary of all answers, and then the status, in one pass that keeps neither the stream nor a list.
fold : {A B : Set} → (B → A → B) → B → Stream A → B × Status
fold f b (yield v s) = fold f (f b v) s
fold f b (done p)    = b , p

-- The status alone. It stands behind every answer, so asking for it runs the whole search.
final : {A : Set} → Stream A → Status
final (yield _ s) = final s
final (done p)    = p

-- At most k answers. Who stops before the end has no status, and the type says so.
record Taken (A : Set) : Set where
  constructor taken
  field
    front  : List A
    ended  : Maybe Status
open Taken public

more : {A : Set} → A → Taken A → Taken A
more v t = taken (v ∷ front t) (ended t)

take : {A : Set} → Nat → Stream A → Taken A
take zero    s           = taken [] nothing
take (suc k) (yield v s) = more v (take k s)
take (suc k) (done p)    = taken [] (just p)

------------------------------------------------------------------------
-- What a stream means. Only the proofs use this.

decode : {A : Set} → Stream A → Outcome A
decode (yield v s) = outcome (v ∷ Outcome.answers (decode s)) (Outcome.status (decode s))
decode (done p)    = outcome [] p
