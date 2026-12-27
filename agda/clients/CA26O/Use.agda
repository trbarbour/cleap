{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26O, what the user of a CA19F package runs: CA23Q's client with CA25A's list for
-- the solver. That is the keys of the sum, and in front of them the first key of all draws.
-- The evidence is still chosen by name, and `the-sum's` doesn't count the key in front.
--
-- CA25A takes that key from CA19F's list of all draws, where each key stays at its last
-- place. Making that list takes a walk along it for each key. Without an index this finds
-- the key alone: the first one that doesn't come again. That is one walk, unless the first
-- keys do come again. With the index for gathering, CA21L's list is made instead.
module CA26O.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA19F.Program using (Point; keysᴱ)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Verdict)
open import CA20F.Use using (Evidence)
open import CA21L.Distinct using (keys-indexed)
open import CA22O.Use using (Indexes; gathering; solver; sum-keys; counted; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late)
open import CA25A.Use using (led-by)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

comes-in : ID → List ID → Bool
comes-in i []       = false
comes-in i (j ∷ js) = sameID j i || comes-in i js

unless-again : Bool → ID → List ID → List ID
unless-again true  i ls = ls
unless-again false i ls = i ∷ []

-- The first key that doesn't come again, as a list of one key, or of none
leader-of : List ID → List ID
leader-of []       = []
leader-of (i ∷ is) = unless-again (comes-in i is) i (leader-of is)

-- Only the first key of this list is used, if there is one.
leader : (gathering : Bool) → Point → List ID
leader false P = leader-of (keysᴱ (Point.scope P) (Point.numbers P))
leader true  P = keys-indexed P

module _ (k m : Nat) where

  -- `ks` are the keys of the sum. They are made once, for the solver and for the evidence.
  quick-with-led : Indexes → Evidence → Nat → Point → List ID → List (Nat × Nat) × Verdict
  quick-with-led x v t P ks = once (told-late m (counted (gathering x) v P ks)) (made-on k m (solver x) (led-by (leader (gathering x) P) ks) t P)

  whole-with-led : Indexes → Evidence → Nat → Point → List ID → Outcome (Nat × Nat)
  whole-with-led x v t P ks = once (settled-late m (counted (gathering x) v P ks)) (made-on k m (solver x) (led-by (leader (gathering x) P) ks) t P)

  quick-led : Indexes → Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-led x v (hints-for t P) T = once (quick-with-led x v t P) (sum-keys (gathering x) P)
  quick-led x v plain           T = once from-outcome (search m [] T)

  whole-led : Indexes → Evidence → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-led x v (hints-for t P) T = once (whole-with-led x v t P) (sum-keys (gathering x) P)
  whole-led x v plain           T = search m [] T

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-led : List (Nat × Nat) × Verdict
    ask-quick-led = quick-led x v (route o s γ) (tree o s γ)

    ask-led : Outcome (Nat × Nat)
    ask-led = whole-led x v (route o s γ) (tree o s γ)
