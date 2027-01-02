{-# OPTIONS --safe --cubical-compatible #-}

module CA39P.Enough where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime using (Supply; Outcome; outcome; answers; status; Exhausted; exhausted; cut)
open import CA35B.Language using (Condition)
open import CA35B.Rows using (Of; all; wanted)
open import CA36A.Wider using (Single)
open import CA37B.Rows using (beside-search; beside-right; beside-ends; Enough)

-- A consumer of complete replies does not need any route choice.
finished : {A : Set} (xs : List A) (o : Outcome A) → Of xs o → Exhausted (status o) →
  o ≡ outcome xs exhausted
finished xs (outcome vs cut) p ()
finished xs (outcome vs exhausted) p e = cong (λ ys → outcome ys exhausted) (all p e)

module _ (s : Supply) (H : Condition) (b t c f : Nat) where
  read : Single H b → Outcome (Nat × Nat)
  read = beside-search s b t c f

  same-if-done : (p q : Single H b) → Exhausted (status (read p)) → Exhausted (status (read q)) →
    read p ≡ read q
  same-if-done p q e d =
    trans (finished (wanted H b t c) (read p) (beside-right s b t c f H p) e)
      (sym (finished (wanted H b t c) (read q) (beside-right s b t c f H q) d))

  same-if-enough : (p q : Single H b) → Enough s b t c f → read p ≡ read q
  same-if-enough p q k = same-if-done p q (beside-ends s b t c f p k) (beside-ends s b t c f q k)
