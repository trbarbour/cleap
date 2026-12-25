{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13B, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. It imports Agda.Builtin.Strict, so no module of the verified core may
-- import it. A request is `<engine><member><demand> <k> <n> <fuel> <quota>`:
--
--   engine  l CA11F's machine, with the runtime's list   c the machine with compressed stores
--   member  t `triangle k`   c `calls k n`   p `pairs k n`   u `upTo k` (generated; t and u ignore n)
--           d `down k n`     f `far k n`     (written by hand)
--   demand  v slices of `quota` transitions, and one release at the end: status, count, sum
--           c the same, with a release after every slice
--           1 slices until the first answer
--           k how many slices, the most items pending at a pause, and the most that their
--             stores hold: bindings for l, nodes for c, counted item by item
--           t what every slice releases, its phase, and what is pending
--
-- Both engines run through the same loops. No proof is imported.
module CA13B.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
import CA10F.Workload as W
open import CA10F.Program using (totals; showStatus)
open import CA11C.Compressed using (Trie; leaf; node)
open import CA11C.Deep using (calls-tree; pairs-tree)
open import CA11C.Workloads using (far)
open import CA11F.Machine as L using (Phase; paused; finished; length)
open import CA13B.Machine as C using ()
open import CA13B.Workloads using (down)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Work : Set where
  constructor work
  field
    ty   : Ty
    tree : Tree (Val ty)

works : Char → Nat → Nat → Maybe Work
works 't' k n = just (work _ (W.tree W.full k))
works 'u' k n = just (work _ (W.tree W.chain k))
works 'c' k n = just (work nat (calls-tree k n))
works 'p' k n = just (work nat (pairs-tree k n))
works 'd' k n = just (work nat (down k n))
works 'f' k n = just (work nat (far k n))
works _   k n = nothing

------------------------------------------------------------------------
-- What the loops need of a machine. They call it once a slice, not once a transition.

record Engine (A : Set) : Set₁ where
  field
    State   : Set
    open′   : Nat → Tree A → State
    resume  : Nat → State → State
    collect : State → List A × State
    so-far  : State → List A
    phase   : State → Phase
    pending : State → Nat
    kept    : State → Nat

nodes : Trie Bool → Nat
nodes leaf           = 0
nodes (node _ _ l r) = suc (nodes l + nodes r)

listed : {A : Set} → Engine A
listed {A} = record
  { State = L.State A ; open′ = λ n x → L.start n [] x ; resume = L.resume ; collect = L.collect ; so-far = L.so-far
  ; phase = L.phase ; pending = L.pending ; kept = λ σ → go (L.frontier σ) }
  where
  go : List (L.Item A) → Nat
  go []                 = 0
  go (L.item _ δ _ ∷ k) = length δ + go k

compressed : {A : Set} → Engine A
compressed {A} = record
  { State = C.State A ; open′ = λ n x → C.start n leaf x ; resume = C.resume ; collect = C.collect ; so-far = C.so-far
  ; phase = C.phase ; pending = C.pending ; kept = λ σ → go (C.frontier σ) }
  where
  go : List (C.Item A) → Nat
  go []                 = 0
  go (C.item _ t _ ∷ k) = nodes t + go k

engines : Char → Maybe ({A : Set} → Engine A)
engines 'l' = just listed
engines 'c' = just compressed
engines _   = nothing

------------------------------------------------------------------------
-- The loops. Each has its own bound on the slices, larger than any run here needs.

many : Nat
many = 1000000000000

larger : Nat → Nat → Nat
larger a b with a < b
... | true  = b
... | false = a

showPhase : Phase → String
showPhase paused       = "paused"
showPhase (finished s) = showStatus s

showTotals : Status → Nat × Nat → String
showTotals s (count , sum) = showStatus s & " " & primShowNat count & " " & primShowNat sum & "\n"

module Loops (τ : Ty) (e : Engine (Val τ)) (q : Nat) where
  open Engine e

  at-end : Nat → State → String
  at-end zero    σ = "too many slices\n"
  at-end (suc m) σ with resume q σ
  ... | ρ with phase ρ
  ...   | finished s = showTotals s (totals τ (so-far ρ) 0 0)
  ...   | paused     = at-end m ρ

  releasing : Nat → State → Nat → Nat → String
  releasing zero    σ count sum = "too many slices\n"
  releasing (suc m) σ count sum with collect (resume q σ)
  ... | vs , ρ with totals τ vs count sum | phase ρ
  ...   | count′ , sum′ | finished s = showTotals s (count′ , sum′)
  ...   | count′ , sum′ | paused     = releasing m ρ count′ sum′

  first : Nat → State → String
  first zero    σ = "too many slices\n"
  first (suc m) σ with resume q σ
  ... | ρ with so-far ρ | phase ρ
  ...   | v ∷ _ | _          = showValue τ v & "\n"
  ...   | []    | finished _ = "none\n"
  ...   | []    | paused     = first m ρ

  counting : Nat → State → Nat → Nat → Nat → String
  counting zero    σ slice most held = "too many slices\n"
  counting (suc m) σ slice most held with resume q σ
  ... | ρ with phase ρ
  ...   | finished _ = primShowNat (suc slice) & " " & primShowNat most & " " & primShowNat held & "\n"
  ...   | paused     = primForce (larger most (pending ρ)) λ most′ → primForce (larger held (kept ρ)) λ held′ → primForce (suc slice) λ slice′ →
                       counting m ρ slice′ most′ held′

  trace : Nat → State → String
  trace zero    σ = "too many slices\n"
  trace (suc m) σ with collect (resume q σ)
  ... | vs , ρ = all vs & showPhase (phase ρ) & " " & primShowNat (pending ρ) & more (phase ρ)
    where
    all : List (Val τ) → String
    all []       = ""
    all (v ∷ vs) = showValue τ v & " " & all vs
    more : Phase → String
    more paused       = "; " & trace m ρ
    more (finished _) = "\n"

  perform : Char → State → String
  perform 'v' σ = at-end many σ
  perform 'c' σ = releasing many σ 0 0
  perform '1' σ = first many σ
  perform 'k' σ = counting many σ 0 0 0
  perform 't' σ = trace many σ
  perform _   σ = "not a request\n"

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc m) cs with number cs
... | just (n , ' ' ∷ ds) = more (numbers m ds)
  where
  more : Maybe (List Nat) → Maybe (List Nat)
  more (just ns) = just (n ∷ ns)
  more nothing   = nothing
... | _ = nothing

program : String → String
program input = read (primStringToList input)
  where
  -- A quota of zero would never end.
  go : Char → Char → Char → Maybe (List Nat) → String
  go e m d (just (k ∷ n ∷ fuel ∷ suc q ∷ [])) with engines e | works m k n
  ... | just by | just (work τ x) = Loops.perform τ by (suc q) d (Engine.open′ {Val τ} by fuel x)
  ... | _       | _               = "not a request\n"
  go _ _ _ _ = "not a request\n"

  read : List Char → String
  read (e ∷ m ∷ d ∷ ' ' ∷ cs) = go e m d (numbers 3 cs)
  read _                      = "not a request\n"
