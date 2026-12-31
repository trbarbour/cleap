{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, what computes, second part: CA35S's client with CA36D's parts beside it. The client pays as before, one solve at a time. After each
-- solve only the parts with this question are renewed. So the limits by region can be read after any solve, and only what the solve has
-- changed is worked out for them.

module CA36S.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Asked ; question)
open import CA36D.Client using (module Regional)
open import CA36S.Kept

private variable
  n : Nat

-- One region tells nothing new, as in CA36D.
narrowed : Tally → Limits → Limits
narrowed (suc (suc _) , l) k = narrower k l
narrowed _                 k = k

-- What the parts make of the client's own limits. If these meet, no part is looked at.
by-parts : List (Part n) → Limits → Limits
by-parts ps k = choose (meets k) k (narrowed (total ps) k)

module Watching (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Regional which group meet number xs ns steps period public

  data Watched : Set where
    watched : State → List (Part n) → Watched

  its-state : Watched → State
  its-state (watched s _) = s

  its-parts : Watched → List (Part n)
  its-parts (watched _ ps) = ps

  begin-watched : Hints n → (budget : Nat) → Watched
  begin-watched zs b = with-parts (opening zs b)
    where
    with-parts : State → Watched
    with-parts s = watched s (all-parts which ns (its-ledger s))

  -- The newest question that was paid, if one was
  newest : (old new : State) → List (Asked n) → List (Part n) → List (Part n)
  newest old new []      ps = ps
  newest old new (q ∷ _) ps = answered which ns (its-ledger old) (its-ledger new) (question q) ps

  mutual

    -- So many solves. The second number is how many are left.
    watch : Nat → Watched → Watched × Nat
    watch zero    w               = w , zero
    watch (suc a) (watched s ps) = after a s ps (spend 1 s)

    after : Nat → State → List (Part n) → State × Nat → Watched × Nat
    after a old ps (new , zero)  = watch a (watched new (newest old new (paid new) ps))
    after a old ps (new , suc _) = watched new ps , suc a

  watch-more : Nat → Watched × Nat → Watched × Nat
  watch-more a (w , left) = watch (left + a) w

  watch-all : List Nat → Watched × Nat → Watched × Nat
  watch-all []       w = w
  watch-all (a ∷ as) w = watch-all as (watch-more a w)

  -- The limits by region, from the parts
  part-limits : Watched → Limits
  part-limits (watched s ps) = by-parts ps (limits s)
