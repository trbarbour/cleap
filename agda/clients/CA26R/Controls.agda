{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26R, closed cases with results written by hand: what a run says about its answers, its
-- inspections and its calls, and ways to go wrong.
module CA26R.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA13I.Replay using (Trace ; trace)
open import CA23R.Routes using (going-on ; tracing)
open import CA23R.Streams using (each)
open import CA25N.Purse
open import CA25N.Series using (Rule ; whole ; at-most ; Job ; job ; total)
open import CA25O.Controls using (a ; b ; zero-one ; five ; up-to-three ; from-one ; from-odd ; from-zero ; reads-b ; not-false)
open import CA25O.Delay using (Patience ; always ; only)
open import CA25P.Scoped using (Record ; module Successes)
open import CA26R.Client
open import CA26R.Waits

unknowns : (Unknown → Set) → Set
unknowns P = P scoped × P plain

-- Two calls in a row use the same trees, so that the purse goes on.
small large : Job Nat Nat
small = job zero-one five 3 []        -- 3 nodes and 1, one key: 4 looks and no comparison
large = job up-to-three five 3 []     -- 7 nodes and 1: 8 looks

------------------------------------------------------------------------
-- 1. When there is an inspection. The first success has no answer, the second one has.

plenty : Purse
plenty = purse 90 90

-- The answer comes from the last success, so there's nothing left to prepare for.
waits : unknowns λ k → Running.calls (going-on from-one) always whole k plenty (small ∷ []) ≡ yield (answer 6) (yield (over exhausted) (done exhausted))
waits = refl , refl
-- With a patience of one the inspection comes before anybody has seen an answer.
too-early : unknowns λ k → Running.calls (going-on from-one) (only 1) whole k plenty (small ∷ []) ≡ yield (inspected (purse 4 0)) (yield (answer 6) (yield (over exhausted) (done exhausted)))
too-early = refl , refl

Every-patience-is-calm : Set
Every-patience-is-calm = (w : Patience) → Calm false (Running.calls (going-on from-one) w whole scoped plenty (small ∷ []))
not-every-patience : Every-patience-is-calm → ⊥
not-every-patience h = h (only 1)

-- The proved guarantee has a premise, and here it holds for a patience of two.
two-are-enough : Calm false (Running.calls (going-on from-one) (only 2) whole scoped plenty (small ∷ []))
two-are-enough = tt

-- One inspection for the whole call, after the first answer
once : unknowns λ k → Running.calls (going-on from-odd) always whole k plenty (large ∷ [])
     ≡ yield (answer 6) (yield (inspected (purse 8 0)) (yield (answer 8) (yield (over exhausted) (done exhausted))))
once = refl , refl
-- None without a success, and none if no success gives an answer
none : unknowns λ k → Running.calls (going-on from-odd) always whole k plenty (job fail five 3 [] ∷ job (ret 2) five 3 [] ∷ large ∷ [])
     ≡ yield (over exhausted) (yield (over exhausted) (yield (answer 6) (yield (inspected (purse 8 0)) (yield (answer 8) (yield (over exhausted) (done exhausted))))))
none = refl , refl

------------------------------------------------------------------------
-- 2. One allowance for all calls

-- Ten looks: the second inspection gets the two that are left, and doesn't come to a result.
runs-out : unknowns λ k → Running.calls (going-on from-odd) always whole k (purse 10 9) (large ∷ large ∷ [])
         ≡ yield (answer 6) (yield (inspected (purse 8 0)) (yield (answer 8) (yield (over exhausted)
           (yield (answer 6) (yield (inspected (purse 2 0)) (yield (answer 8) (yield (over exhausted) (done exhausted))))))))
runs-out = refl , refl
-- No more than five for one inspection
five-each : unknowns λ k → bills (Running.calls (going-on from-odd) always (at-most (purse 5 5)) k (purse 11 9) (large ∷ large ∷ large ∷ [])) ≡ purse 5 0 ∷ purse 5 0 ∷ purse 1 0 ∷ []
five-each = refl , refl
-- Without a comparison left none is begun. It costs nothing, and the answers are the same.
nothing-left : unknowns λ k → Running.calls (going-on from-odd) always whole k (purse 90 0) (large ∷ [])
             ≡ yield (answer 6) (yield (inspected (purse 0 0)) (yield (answer 8) (yield (over exhausted) (done exhausted))))
nothing-left = refl , refl
-- A call that waits to its end leaves its share to the next one.
saved : unknowns λ k → bills (Running.calls (going-on from-odd) always whole k (purse 8 9) (job (choice a (ret 0) (ret 2)) five 3 [] ∷ large ∷ [])) ≡ purse 8 0 ∷ []
saved = refl , refl

-- Wrong: every call has the whole allowance again.
again : Unknown → Purse → List (Job Nat Nat) → List Purse
again k m []       = []
again k m (j ∷ js) = bills (Running.calls (going-on from-odd) always whole k m (j ∷ [])) ++ again k m js
too-much : unknowns λ k → total (again k (purse 10 9) (large ∷ large ∷ [])) ≡ purse 16 0
too-much = refl , refl

------------------------------------------------------------------------
-- 3. Trees with a common key: both numbers read `b`. The first success has no pair.

-- One key of the first tree is compared once: 3 looks and 1 there, and 1 comparison.
own-decisions : unknowns λ k → Running.calls tracing (only 0) whole k plenty (job reads-b not-false 2 [] ∷ [])
              ≡ yield (inspected (purse 4 1)) (yield (answer (trace (1 , 5) ((a , false) ∷ (b , true) ∷ []) 0)) (yield (answer (trace (1 , 6) ((a , true) ∷ (b , true) ∷ []) 0)) (yield (over exhausted) (done exhausted))))
own-decisions = refl , refl
-- The same if the inspection stops before the common key
stopped : unknowns λ k → Running.calls tracing (only 0) whole k (purse 3 9) (job reads-b not-false 2 [] ∷ [])
        ≡ yield (inspected (purse 3 0)) (yield (answer (trace (1 , 5) ((a , false) ∷ (b , true) ∷ []) 0)) (yield (answer (trace (1 , 6) ((a , true) ∷ (b , true) ∷ []) 0)) (yield (over exhausted) (done exhausted))))
stopped = refl , refl
-- If the caller has decided `b`, there is one success, and one unit is saved. The inspection still
-- finds `b` in both trees, as their reached parts keep a decided split with its other side failed.
decided-before : unknowns λ k → Running.calls tracing (only 0) whole k plenty (job reads-b not-false 2 ((b , true) ∷ []) ∷ [])
               ≡ yield (inspected (purse 4 1)) (yield (answer (trace (1 , 5) ((a , false) ∷ (b , true) ∷ []) 1)) (yield (answer (trace (1 , 6) ((a , true) ∷ (b , true) ∷ []) 1)) (yield (over exhausted) (done exhausted))))
decided-before = refl , refl

-- Wrong: one record for all successes, though nobody knows that the trees have no common key. The
-- first two pairs go against the first tree's own decision.
one-record : Run (Trace (Nat × Nat))
one-record = follow (each (Running.alone-way tracing always whole scoped [] not-false r) (Running.successes-of tracing always whole scoped (job reads-b not-false 4 []) reads-b r) exhausted) done
  where
  r : Record Nat
  r = Successes.record-at {Nat} {Nat} (λ _ → true) [] not-false 4 []
contradicts : one-record ≡ yield (answer (trace (0 , 5) ((a , false) ∷ (b , true) ∷ (b , false) ∷ []) 1)) (yield (answer (trace (0 , 6) ((a , true) ∷ (b , true) ∷ (b , false) ∷ []) 1))
                             (yield (answer (trace (1 , 5) ((a , false) ∷ (b , true) ∷ (b , true) ∷ []) 1)) (yield (answer (trace (1 , 6) ((a , true) ∷ (b , true) ∷ (b , true) ∷ []) 1)) (done exhausted))))
contradicts = refl

------------------------------------------------------------------------
-- 4. Statuses. The client can't go on from 0 with one unit, as `a` has used it.

cuts-stay : unknowns λ k → Running.calls (going-on from-zero) always whole k plenty (job zero-one five 1 [] ∷ job zero-one five 2 [] ∷ [])
          ≡ yield (over cut) (yield (answer 5) (yield (answer 5) (yield (inspected (purse 4 0)) (yield (over exhausted) (done exhausted)))))
cuts-stay = refl , refl
no-calls : unknowns λ k → Running.calls (going-on from-zero) always whole k plenty [] ≡ done exhausted
no-calls = refl , refl
-- After the patience has ended a cut that came before is still there.
cut-before : unknowns λ k → Running.calls (going-on from-zero) (only 1) whole k plenty (job zero-one five 1 [] ∷ []) ≡ yield (inspected (purse 4 0)) (yield (over cut) (done exhausted))
cut-before = refl , refl
