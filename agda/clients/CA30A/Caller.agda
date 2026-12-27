{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A, a caller of CA19F.Certified, from the query to the theorem about its answers.
-- It takes the client and the evidence from that module alone. Everything else here is the
-- query's own: its source, what the generator makes of it, and its arguments.
module CA30A.Caller where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime using (Supply; Decisions; Outcome; search)
open import Kics.Examples
open import Link.Certify
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled)
open import CA19F.HandOver
open import CA19F.Queries using (R-free)
open import CA19F.Certified

------------------------------------------------------------------------
-- 1. The query. A parcel costs t. There are up to a red stamps and up to b blue ones, for
-- one unit each, and up to c stamps for two. It replies how many of one unit and how many
-- of two. So a reply comes once for each way to share out the colours.

stamps : Nat → Nat → Nat → Nat → Pair
stamps t a b c = bind x ⇐ upTo a inn (bind y ⇐ upTo b inn (bind z ⇐ upTo c inn
  settled (minus t ((x + y) + (z + z))) (pair (x + y) z)))

-- 2. The offer. Both lines are what a user of CA19F.Client writes too.

unquoteDecl stampsᴸ stampsᴱ R-stamps = certify R-free (quote stamps) stampsᴸ stampsᴱ R-stamps
unquoteDecl stamps-offer = hand-over R-stamps (quote stamps) stamps-offer

-- 3. The evidence, once for all numbers and all supplies.

Four : Ctx
Four = ∅ ▸ nat ▸ nat ▸ nat ▸ nat

arguments : Nat → Nat → Nat → Nat → Envᴸ Four
arguments t a b c = (((tt , numᴸ t) , numᴸ a) , numᴸ b) , numᴸ c

-- One entry for each argument. They are numerals, because `arguments` makes them so.
arguments-drawn : (t a b c : Nat) → Drawn-all Four (arguments t a b c)
arguments-drawn t a b c = (((tt , a-numeral t refl) , a-numeral a refl) , a-numeral b refl) , a-numeral c refl

-- One entry for each `bind`, in the order of the source. Agda reads the draw off the offer,
-- and `refl` says that it is `upTo` of that argument.
stamps-chain : (s : Supply) (t a b c : Nat) → Chain-offer stamps-offer s (arguments t a b c)
stamps-chain s t a b c = an-upTo _ a refl , an-upTo _ b refl , an-upTo _ c refl , tt

-- 4. The calls: a fresh one, and one after decisions.

module _ (s : Supply) (k m t a b c : Nat) where

  ask-stamps : Outcome (Nat × Nat)
  ask-stamps = ask-chain stamps-offer s (arguments t a b c) (arguments-drawn t a b c) (stamps-chain s t a b c) k m

  ask-stamps-after : Decisions → Outcome (Nat × Nat)
  ask-stamps-after = ask-chain-after stamps-offer s (arguments t a b c) (arguments-drawn t a b c) (stamps-chain s t a b c) k m

-- 5. What the caller knows of them, for all numbers, fuels and budgets.

  ask-stamps-right : ask-stamps ≡ search m [] (tree stamps-offer s (arguments t a b c))
  ask-stamps-right = chain-right stamps-offer s (arguments t a b c) (arguments-drawn t a b c) (stamps-chain s t a b c) k m

  ask-stamps-after-right : (δ : Decisions) → ask-stamps-after δ ≡ search m δ (tree stamps-offer s (arguments t a b c))
  ask-stamps-after-right = chain-after-right stamps-offer s (arguments t a b c) (arguments-drawn t a b c) (stamps-chain s t a b c) k m
