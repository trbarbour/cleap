{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13C, closed trees with releases written by hand, and clients that use a
-- state twice.
module CA13C.Controls where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11E.Price using (price)
open import CA11F.Machine
open import CA11F.Labelled
open import CA11F.Meaning using (reported)
open import CA11F.Work using (work; finish)
open import CA11F.Controls using (at-root; sevens; residual; cut-late; a; b; c)
open import CA13C.Delivery
open import CA13C.Ghost

------------------------------------------------------------------------
-- The smallest example: two equal answers, taken on both sides of a pause

both-sides : Trace
both-sides = go 2 ∷ take ∷ go 1 ∷ take ∷ []

both-sides-given : releases both-sides (at-root 1 sevens) ≡ (7 ∷ []) ∷ (7 ∷ []) ∷ []
both-sides-given = refl

both-sides-settled : Settled (after both-sides (at-root 1 sevens))
both-sides-settled = tt , refl

module Sevens = Received 1 [] sevens (λ _ d → d) (λ _ _ _ e → e)

-- The values are the same, the derivations aren't.
which : (Sevens.label both-sides {7} (inl refl) ≡ inl refl) × (Sevens.label both-sides {7} (inr (inl refl)) ≡ inr refl)
which = refl , refl

left-once : Sevens.ExactlyOnce both-sides {7} (inl refl)
left-once = Sevens.exactly-once-all both-sides both-sides-settled tt (inl refl)

------------------------------------------------------------------------
-- Two collections with nothing between them, and none before the end

twice : releases (go 2 ∷ take ∷ take ∷ go 1 ∷ take ∷ []) (at-root 1 sevens) ≡ (7 ∷ []) ∷ [] ∷ (7 ∷ []) ∷ []
twice = refl

-- An empty release says nothing about what is to come.
too-early : releases (take ∷ go 3 ∷ take ∷ []) (at-root 1 sevens) ≡ [] ∷ (7 ∷ 7 ∷ []) ∷ []
too-early = refl

-- Drained, but not collected: the answers are still in the state.
uncollected : (releases (go 3 ∷ []) (at-root 1 sevens) ≡ []) × (so-far (after (go 3 ∷ []) (at-root 1 sevens)) ≡ 7 ∷ 7 ∷ [])
uncollected = refl , refl

------------------------------------------------------------------------
-- A release when a path was cut already and another one is pending

early : Tree Nat
early = choice a (choice b (ret 0) (choice c (ret 1) fail)) (ret 2)

to-the-cut : Trace
to-the-cut = go 4 ∷ take ∷ []

at-the-cut : (releases to-the-cut (at-root 2 early) ≡ (0 ∷ []) ∷ [])
           × (after to-the-cut (at-root 2 early) ≡ state [] cut (item 1 ((a , true) ∷ []) (ret 2) ∷ []))
at-the-cut = refl , refl

-- The cut comes from what was done, and the pending work has none.
two-statuses : (processed to-the-cut (at-root 2 early) ≡ cut) × (outstanding (after to-the-cut (at-root 2 early)) ≡ exhausted)
two-statuses = refl , refl

-- The other way round: nothing cut yet, and what is pending will be.
other-statuses : (processed (go 2 ∷ []) (at-root 1 cut-late) ≡ exhausted) × (outstanding (after (go 2 ∷ []) (at-root 1 cut-late)) ≡ cut)
other-statuses = refl , refl

-- To the end. The derivation of 1 has price 3 and isn't given with fuel 2.
cut-to-the-end : (releases (to-the-cut ++ closing 1) (at-root 2 early) ≡ (0 ∷ []) ∷ (2 ∷ []) ∷ [])
               × (seen (after (to-the-cut ++ closing 1) (at-root 2 early)) ≡ cut)
               × (search 2 [] early ≡ outcome (0 ∷ 2 ∷ []) cut)
               × (price {v = 1} [] early (inl (inr (inl refl))) ≡ 3)
cut-to-the-end = refl , refl , refl , refl

------------------------------------------------------------------------
-- A finished run with nothing in the state

finished-run : State Nat
finished-run = after both-sides (at-root 1 sevens)

still-finished : (finished-run ≡ state [] exhausted []) × (releases (take ∷ go 5 ∷ take ∷ []) finished-run ≡ [] ∷ [] ∷ [])
still-finished = refl , refl

-- Every answer was given, and the run isn't finished: the client can't know it yet.
only-failures : (releases (go 2 ∷ take ∷ []) (at-root 2 residual) ≡ (1 ∷ []) ∷ [])
              × (phase (after (go 2 ∷ take ∷ []) (at-root 2 residual)) ≡ paused)
              × (answers (search 2 [] residual) ≡ 1 ∷ [])
only-failures = refl , refl , refl

------------------------------------------------------------------------
-- Quotas. Zero now and then does no harm.

now-and-then : Nat → Nat
now-and-then zero                = 0
now-and-then (suc zero)          = 2
now-and-then (suc (suc zero))    = 0
now-and-then (suc (suc (suc _))) = 1

now-and-then-reaches : Reaches now-and-then (work (at-root 1 sevens))
now-and-then-reaches = 3 , tt

now-and-then-given : releases (rounds 4 now-and-then) (at-root 1 sevens) ≡ [] ∷ (7 ∷ []) ∷ [] ∷ (7 ∷ []) ∷ []
now-and-then-given = refl

zero-doesn't-reach : Reaches (λ _ → zero) (work (at-root 1 sevens)) → ⊥
zero-doesn't-reach r = idle-forever (suc (fst r)) 1 [] sevens (fst (reaches-settles (λ _ → zero) (at-root 1 sevens) r))

-- A client that takes as soon as it has seen the end, and goes on until then.
at-the-end : Policy Nat
at-the-end _ paused       = go 2
at-the-end _ (finished _) = take

at-the-end-plays : (play 3 at-the-end [] (at-root 1 sevens) ≡ ((7 ∷ 7 ∷ []) ∷ [] , state [] exhausted []))
                 × (chosen 3 at-the-end [] (at-root 1 sevens) ≡ go 2 ∷ go 2 ∷ take ∷ [])
at-the-end-plays = refl , refl

------------------------------------------------------------------------
-- States used twice

halfway : State Nat
halfway = resume 2 (at-root 1 sevens)

-- The client takes the first 7, and then goes on from the state before that.
again : replayed (go 1 ∷ take ∷ []) halfway ≡ 7 ∷ 7 ∷ 7 ∷ []
again = refl

again-is-wrong : replayed (go 1 ∷ take ∷ []) halfway ≡ answers (search 1 [] sevens) → ⊥
again-is-wrong ()

-- It is the LEFT 7 that comes twice. The list 7, 7, 7 alone can't show it.
halfway⁺ : State⁺ (Derivation [] sevens)
halfway⁺ = resume⁺ 2 (start⁺ 1 [] sevens (λ _ d → d))

again-labelled : so-far⁺ halfway⁺ ++ so-far⁺ (resume⁺ 1 halfway⁺) ≡ (7 , inl refl) ∷ (7 , inl refl) ∷ (7 , inr refl) ∷ []
again-labelled = refl

-- Going on from an old state without a release between is harmless: nothing had left it.
harmless : delivered (go 1 ∷ take ∷ []) halfway ≡ 7 ∷ 7 ∷ []
harmless = refl

-- A release that the client drops is gone. The state doesn't have it any more.
dropped : reported (finish (after (take ∷ []) halfway)) ≡ outcome (7 ∷ []) exhausted
dropped = refl
