{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F, the part that runs: CA17B's search, which can pause while it opens what
-- waits, with CA17D's compressed stores. One microstep takes one waiting choice and makes
-- the two stores of its sides. The transitions of a round are CA17D's own function, and
-- the lookup and update are CA11C's. No proof is here.
module CA18F.Machine where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; put)
open import CA11F.Machine using (onto)
open import CA14G.Machine using (module Keep)
open import CA17B.Machine using (Phase; running; preparing; over) public
open import CA17D.Machine as C using (Item; item; Waiting; waits) public

------------------------------------------------------------------------
-- States, as in CA17B: `opening g vs ws i k` has the untouched choices `ws`, the one that
-- came last first, and in `i ∷ k` the sides of those already transferred, leftmost first.

data State (A : Set) : Set where
  searching : List A → List (Item A) → List (Waiting A) → State A
  opening   : Nat → List A → List (Waiting A) → Item A → List (Item A) → State A

-- Only for the compiled program (step CA20G). Agda's compiler unfolds `lift`, and then the
-- argument stands there three times and is computed three times. It leaves `once` as a
-- call, so the argument is computed once. For proofs `once f x` is `f x`.
private
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

lift : {A : Set} → C.State A → State A
lift σ = searching (C.latest σ) (C.now σ) (C.later σ)

start : {A : Set} → Nat → Trie Bool → Tree A → State A
start n t x = lift (C.start n t x)

------------------------------------------------------------------------
-- Microsteps

open-one : {A : Set} → Nat → List A → Waiting A → List (Waiting A) → List (Item A) → State A
open-one g vs (waits t i l r) ws k = opening g vs ws (item g (put i false t) l) (item g (put i true t) r ∷ k)

raise : {A : Set} → Nat → State A → State A
raise g (searching vs [] (w ∷ ws)) = open-one g vs w ws []
raise g σ                          = σ

step : {A : Set} → State A → State A
step (searching vs [] ws)               = searching vs [] ws
step (searching vs (item n t x ∷ k) ws) = once lift (C.advance vs ws n t x k)
step (opening g vs (w ∷ ws) i k)        = open-one g vs w ws (i ∷ k)
step (opening g vs []       i k)        = searching vs (i ∷ k) []

resume : {A : Set} → Nat → State A → State A
resume zero    σ                         = σ
resume (suc q) (searching vs [] ws)      = searching vs [] ws
resume (suc q) σ@(searching _ (_ ∷ _) _) = resume q (step σ)
resume (suc q) σ@(opening _ _ _ _ _)     = resume q (step σ)

------------------------------------------------------------------------
-- What can be seen at a pause. `Phase` is CA17B's type, so statuses can be compared.

phase : {A : Set} → State A → Phase
phase (searching _ []      ws) = over (C.finished ws)
phase (searching _ (_ ∷ _) _)  = running
phase (opening _ _ _ _ _)      = preparing

latest : {A : Set} → State A → List A
latest (searching vs _ _)   = vs
latest (opening _ vs _ _ _) = vs

without : {A : Set} → State A → State A
without (searching _ k ws)   = searching [] k ws
without (opening g _ ws i k) = opening g [] ws i k

collect : {A : Set} → State A → List A × State A
collect σ = onto (latest σ) [] , without σ

------------------------------------------------------------------------
-- On demand. The quota is counted in microsteps.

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
ask grow zero    q       s                                              = s
ask grow (suc k) zero    s                                              = s
ask grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = s
ask grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))         = ask grow (suc k) q (tick grow s)
ask grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ x ∷ _) _)) = ask grow (Keep.still x k) q (tick grow s)
ask grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))              = ask grow (suc k) q (tick grow s)

opening-search : {A : Set} → Nat → Nat → Tree A → Search A
opening-search n g x = search′ g (start n leaf x)

without′ : {A : Set} → Search A → Search A
without′ (search′ g σ) = search′ g (without σ)
