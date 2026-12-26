{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17B, the part that runs: CA14G's search that keeps what waits, with a step to
-- the next limit that can pause. `Keep.raise` opens every waiting choice in one
-- transition. Here each transition opens at most one, and what is half done is data of
-- its own kind, `opening`. All else is CA14G's: the transitions of a round, the order,
-- and what is kept. No proof is here.
module CA17B.Machine where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto)
open import CA14G.Machine

------------------------------------------------------------------------
-- States

data State (A : Set) : Set where
  -- In a round, or at its end: CA14G's state.
  searching : List A → List (Item A) → List (Waiting A) → State A
  -- Between two rounds: `opening g vs ws i k`. The waiting choices `ws` are untouched,
  -- the one that came last first. All behind them in the tree are open already, with
  -- fuel g each, and `i ∷ k` has their sides from left to right. It is never empty, since
  -- the transition that begins this opens a choice. `vs` are the answers held.
  opening   : Nat → List A → List (Waiting A) → Item A → List (Item A) → State A

-- Only for the compiled program (step CA20G). Agda's compiler unfolds `lift`, and then the
-- argument stands there three times and is computed three times. It leaves `once` as a
-- call, so the argument is computed once. For proofs `once f x` is `f x`.
private
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

lift : {A : Set} → Keep.State A → State A
lift σ = searching (Keep.latest σ) (Keep.now σ) (Keep.later σ)

start : {A : Set} → Nat → Decisions → Tree A → State A
start n δ t = lift (Keep.start n δ t)

------------------------------------------------------------------------
-- Transitions

-- Both sides of one choice, put before those that are behind it.
open-one : {A : Set} → Nat → List A → Waiting A → List (Waiting A) → List (Item A) → State A
open-one g vs (waits δ i l r) ws k = opening g vs ws (item g ((i , false) ∷ δ) l) (item g ((i , true) ∷ δ) r ∷ k)

-- At the end of a round this begins the next one, with the limit raised by g + 1. It
-- opens one choice. If nothing waits, or the old round isn't over, it does nothing.
raise : {A : Set} → Nat → State A → State A
raise g (searching vs [] (w ∷ ws)) = open-one g vs w ws []
raise g σ                          = σ

-- The leftmost items are known only when nothing is untouched. So until then no item is
-- searched, and the last transition here only says that the round can go on.
step : {A : Set} → State A → State A
step (searching vs [] ws)               = searching vs [] ws
step (searching vs (item n δ t ∷ k) ws) = once lift (Keep.advance vs ws n δ t k)
step (opening g vs (w ∷ ws) i k)        = open-one g vs w ws (i ∷ k)
step (opening g vs []       i k)        = searching vs (i ∷ k) []

-- At most that many. It stops when the round is over, so a quota that is too large costs nothing.
resume : {A : Set} → Nat → State A → State A
resume zero    σ                              = σ
resume (suc q) (searching vs [] ws)           = searching vs [] ws
resume (suc q) σ@(searching _ (_ ∷ _) _)      = resume q (step σ)
resume (suc q) σ@(opening _ _ _ _ _)          = resume q (step σ)

------------------------------------------------------------------------
-- What can be seen at a pause

-- `preparing` is neither the end of a round nor of the search.
data Phase : Set where
  running preparing : Phase
  over              : Status → Phase

phase : {A : Set} → State A → Phase
phase (searching _ []      ws) = over (Keep.finished ws)
phase (searching _ (_ ∷ _) _)  = running
phase (opening _ _ _ _ _)      = preparing

latest : {A : Set} → State A → List A
latest (searching vs _ _)   = vs
latest (opening _ vs _ _ _) = vs

-- The waiting choices that a raise has still to open, and the items that are ready.
untouched : {A : Set} → State A → List (Waiting A)
untouched (searching _ _ _)    = []
untouched (opening _ _ ws _ _) = ws

ready : {A : Set} → State A → List (Item A)
ready (searching _ k _)   = k
ready (opening _ _ _ i k) = i ∷ k

without : {A : Set} → State A → State A
without (searching _ k ws)   = searching [] k ws
without (opening g _ ws i k) = opening g [] ws i k

collect : {A : Set} → State A → List A × State A
collect σ = onto (latest σ) [] , without σ

------------------------------------------------------------------------
-- On demand, as `Keep.tick` and `Keep.ask`. The growth of the limit is applied once for
-- each raise, when it begins, and what is half open keeps the fuel that it began with.

record Search (A : Set) : Set where
  constructor search′
  field
    gap  : Nat
    now′ : State A
open Search public

tick : {A : Set} → (Nat → Nat) → Search A → Search A
tick grow (search′ g σ@(searching _ [] (_ ∷ _))) = search′ (grow g) (raise g σ)
tick grow (search′ g σ)                          = search′ g (step σ)

ask : {A : Set} → (Nat → Nat) → (k q : Nat) → Search A → Search A
ask grow zero    q       s                                            = s
ask grow (suc k) zero    s                                            = s
ask grow (suc k) (suc q) s@(search′ g (searching _ [] []))            = s
ask grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))       = ask grow (suc k) q (tick grow s)
ask grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ t ∷ _) _)) = ask grow (Keep.still t k) q (tick grow s)
ask grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))            = ask grow (suc k) q (tick grow s)
