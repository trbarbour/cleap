{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q, a desk that answers a page of mixed questions, each after its own decisions.
-- Some are chains, some read a computed or a dependent draw, and one has no package. The page
-- can be answered in four ways, and each of them settles every status:
--
--   certified  CA19F.Certified where the desk has the evidence, which is for chains only.
--              Without it the installed default, CA19F.Client. That takes no decisions, so
--              after some the desk has only the ordinary search.
--   asking     CA29Q's client. It tries the path that always goes on, and settles by itself.
--   indexed    CA30C's client with the path that the question names, by default the one that
--              always goes on. It may say that it doesn't know. Then the desk searches again.
--   ordinary   the ordinary search
--
-- A refused path is no status. Only a second search says how the first one would have ended.
module CA30Q.Desk where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
import CA19F.Client as Installed
open import CA19F.Certified using (Offer; tree; Drawn-all; Chain-offer; ask-chain-after)
open import CA19F.Queries using (change-offer; weighed-offer; bundle-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA28O.Chains using (change-args; change-drawn; change-chain)
import CA29Q.Proposal as Asking
open import CA29S.Queries using (crossed-offer; kept-and-read-offer; kept-only-offer)
open import CA29S.Weighed using (weighed-args)
import CA30C.Use as Indexed

------------------------------------------------------------------------
-- 1. Questions

data Question : Set where
  change        : (t b c : Nat) → Question     -- a chain
  weighed       : (t b : Nat) → Question       -- the second number is computed from the first
  bundle        : (t b c : Nat) → Question     -- the second draw goes up to the first
  crossed       : (t : Nat) → Question         -- two draws that exclude each other
  kept-and-read : (t b : Nat) → Question       -- a choice may hide the draw, but the sum reads it too
  kept-only     : (t b : Nat) → Question       -- the same, and the sum doesn't
  area          : (t b c : Nat) → Question     -- no package

-- A question with its offer, and with the evidence that the desk has for it
record Posed : Set₁ where
  constructor posed
  field
    {scope}  : Ctx
    {source} : Exp scope (nat ⊗ nat)
    {lifted} : Supply → Curried scope Pairᴸ
    offer    : Offer source lifted
    args     : Envᴸ scope
    evidence : Maybe (Drawn-all scope args × Chain-offer offer [] args)

  its-tree : Tree (Nat × Nat)
  its-tree = tree offer [] args

pose : Question → Posed
pose (change t b c)      = posed change-offer (change-args t b c) (just (change-drawn t b c , change-chain t b c))
pose (weighed t b)       = posed weighed-offer (weighed-args b t) nothing
pose (bundle t b c)      = posed bundle-offer (change-args b t c) nothing
pose (crossed t)         = posed crossed-offer (tt , numᴸ t) nothing
pose (kept-and-read t b) = posed kept-and-read-offer (weighed-args b t) nothing
pose (kept-only t b)     = posed kept-only-offer (weighed-args b t) nothing
pose (area t b c)        = posed area-offer (change-args t b c) nothing

record Ask : Set where
  constructor ask
  field
    question  : Question
    budget    : Nat              -- of the solver
    fuel      : Nat
    decisions : Decisions        -- made before
    path      : Decisions        -- goes on where nothing is said

------------------------------------------------------------------------
-- 2. The four ways, for any offer

data Policy : Set where
  certified asking indexed ordinary : Policy

-- The second search is looked at only if the status isn't known.
settle : List (Nat × Nat) × Verdict → Outcome (Nat × Nat) → Outcome (Nat × Nat)
settle (xs , it-is s)   again = outcome xs s
settle (xs , unknown _) again = again

module _ (Q : Posed) (k m : Nat) where
  open Posed Q

  -- What the installed default offers: a pruned search for a fresh question only
  installed : Decisions → Outcome (Nat × Nat)
  installed []        = Installed.ask k m offer [] args
  installed δ@(_ ∷ _) = search m δ its-tree

  by-evidence : Maybe (Drawn-all scope args × Chain-offer offer [] args) → Decisions → Outcome (Nat × Nat)
  by-evidence (just (d , c)) δ = ask-chain-after offer [] args d c k m δ
  by-evidence nothing        δ = installed δ

  answer : Policy → (δ ρ : Decisions) → Outcome (Nat × Nat)
  answer certified δ ρ = by-evidence evidence δ
  answer asking    δ ρ = Asking.ask-after k m δ offer [] args
  answer indexed   δ ρ = settle (Indexed.ask-path k m offer [] args δ ρ) (search m δ its-tree)
  answer ordinary  δ ρ = search m δ its-tree

  -- The same without settling. The status may stay unknown.
  private
    known : Outcome (Nat × Nat) → List (Nat × Nat) × Told
    known (outcome xs s) = xs , told-is s
    as-told : List (Nat × Nat) × Verdict → List (Nat × Nat) × Told
    as-told (xs , it-is s)   = xs , told-is s
    as-told (xs , unknown _) = xs , not-known
    by-evidence-once : Maybe (Drawn-all scope args × Chain-offer offer [] args) → Decisions → List (Nat × Nat) × Told
    by-evidence-once nothing [] = Installed.ask-quick k m offer [] args
    by-evidence-once e       δ  = known (by-evidence e δ)

  first-reply : Policy → (δ ρ : Decisions) → List (Nat × Nat) × Told
  first-reply certified δ ρ = by-evidence-once evidence δ
  first-reply asking    δ ρ = Asking.ask-quick-after k m δ offer [] args
  first-reply indexed   δ ρ = as-told (Indexed.ask-path k m offer [] args δ ρ)
  first-reply ordinary  δ ρ = known (search m δ its-tree)

------------------------------------------------------------------------
-- 3. The desk

reply : Policy → Ask → Outcome (Nat × Nat)
reply p (ask q k m δ ρ) = answer (pose q) k m p δ ρ

page : Policy → List Ask → List (Outcome (Nat × Nat))
page p []       = []
page p (a ∷ as) = reply p a ∷ page p as

-- What the page says as a whole: how many answers, and whether there may be more
total : List (Outcome (Nat × Nat)) → Nat × Status
total []                  = 0 , exhausted
total (outcome xs s ∷ os) = more (total os)
  where
  count : List (Nat × Nat) → Nat → Nat
  count []       n = n
  count (_ ∷ xs) n = suc (count xs n)
  more : Nat × Status → Nat × Status
  more (n , s′) = count xs n , both s s′
