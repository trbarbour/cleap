{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17C, what runs: a search that keeps what waits, as CA14G's `Keep` does, until
-- more choices wait at the end of a round than a threshold allows. Then it lets go of all
-- of them, and from there on it begins each round at the root, as `Again` does. Each limit
-- is one above the last. No proof is here.
module CA17C.Switch where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (onto)
open import CA14G.Machine

-- Whether the list has more than m entries. It looks at m + 1 of them at most.
exceeds : {B : Set} → Nat → List B → Bool
exceeds m       []       = false
exceeds zero    (_ ∷ _)  = true
exceeds (suc m) (_ ∷ ws) = exceeds m ws

data Mode (A : Set) : Set where
  keeping   : Keep.State A → Mode A
  repeating : Again.State A → Mode A

-- `limit` is that of the round in `mode`. When this round is over, it is the last limit
-- that was completed, and the next round begins from it. The tree isn't here, only what it
-- is built from.
record State (S A : Set) : Set where
  constructor state
  field
    limit : Nat
    seed  : S
    mode  : Mode A
open State public

-- `ended`: nothing waits at any limit. `over`: this round is over, and something waits.
data Look : Set where
  going over ended : Look

module _ {S A : Set} (build : S → Tree A) (δ : Decisions) where

  start : Nat → S → State S A
  start n x = state n x (keeping (Keep.start n δ (build x)))

  -- At most that many transitions in this round.
  resume : Nat → State S A → State S A
  resume q (state n x (keeping σ))   = state n x (keeping (Keep.resume q σ))
  resume q (state n x (repeating σ)) = state n x (repeating (Again.resume q σ))

  -- The answers since the last time.
  collect : State S A → List A × State S A
  collect (state n x (keeping (Keep.state vs k ws)))   = onto vs [] , state n x (keeping (Keep.state [] k ws))
  collect (state n x (repeating (Again.state vs s k))) = onto vs [] , state n x (repeating (Again.state [] s k))

  look : State S A → Look
  look (state n x (keeping (Keep.state vs [] [])))             = ended
  look (state n x (keeping (Keep.state vs [] (_ ∷ _))))        = over
  look (state n x (keeping (Keep.state vs (_ ∷ _) ws)))        = going
  look (state n x (repeating (Again.state vs exhausted [])))   = ended
  look (state n x (repeating (Again.state vs cut [])))         = over
  look (state n x (repeating (Again.state vs s (_ ∷ _))))      = going

  -- What the round has to say of its limit, once it is over.
  status-of : State S A → Status
  status-of (state n x (keeping σ))   = Keep.finished (Keep.later σ)
  status-of (state n x (repeating σ)) = Again.seen σ

  -- The next round. While one is going on this does nothing. Answers that weren't
  -- collected stay. When nothing is left, a repeating search doesn't go to the root again.
  turn : Bool → Nat → S → List A → List (Waiting A) → State S A
  turn false n x vs ws = state (n + 1) x (keeping (Keep.raise 0 (Keep.state vs [] ws)))
  turn true  n x vs ws = state (n + 1) x (repeating (Again.state vs exhausted (item′ (Again.before n 0) δ (build x) ∷ [])))
    where open Again using (item′)

  next : Nat → State S A → State S A
  next θ (state n x (keeping (Keep.state vs [] ws)))            = turn (exceeds θ ws) n x vs ws
  next θ s@(state n x (keeping (Keep.state vs (_ ∷ _) ws)))     = s
  next θ (state n x (repeating (Again.state vs exhausted [])))  = state (n + 1) x (repeating (Again.state vs exhausted []))
  next θ (state n x (repeating (Again.state vs cut [])))        = turn true n x vs []
  next θ s@(state n x (repeating (Again.state vs _ (_ ∷ _))))   = s
