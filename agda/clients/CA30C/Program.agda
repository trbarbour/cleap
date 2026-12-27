{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is one of CA29S's queries, a way to
-- ask, perhaps some decisions, a slash, perhaps the decisions of a path, and six numbers:
-- four of the query, the solver's budget and the fuel.
--
--   Is the path a witness, once the decisions are taken?
--   t  CA29S's test
--   f  one walk, and the path asks its list of decisions. The keys are taken as the sum reads them
--   i  one walk, and the path asks an index of them
--
--   a  CA29S's client, trying that path     w  this step's client, by the index and with the solver's list
--   e, z and o are CA28O's: the evidence alone, a second search where it doesn't know, and
--   the ordinary search
--
-- Both lists are written as in CA28O.Program. The path goes on where it has no decision.
module CA30C.Program where

open import Kics.Base
open import Kics.Runtime using (Supply; ID; Decisions)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Offer; Route; hints-for; plain; route)
open import CA19F.Queries using (change-offer; bundle-offer; weighed-offer)
open import CA21L.Distinct using (keys-indexed)
open import CA27B.Numbers using (go-on)
open import CA28O.Chains using (change-args)
open import CA28O.Preset using (route-after)
open import CA28O.Program using (bad; quick-text; decide-by)
import CA28O.Program as Search
open import CA29S.Meet using (witness-route?)
open import CA29S.Queries
import CA29S.Use as Landed
open import CA29S.Weighed using (weighed-args)
open import CA30C.Once using (once-route?)
open import CA30C.Path using (path-route?)
open import CA30C.Use
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

answer : Bool → String
answer true  = "yes\n"
answer false = "no\n"

-- The keys of the draws, which are CA28O.Program's
keys-in : Route → List ID
keys-in (hints-for _ P) = keys-indexed P
keys-in plain           = []

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) where

  after : Char → Decisions → Decisions → String
  after 't' δ ρ = answer (shown (witness-route? (go-on ρ) (route-after δ (route o [] γ))))
  after 'f' δ ρ = answer (shown (once-route? (go-on ρ) (route-after δ (route o [] γ))))
  after 'i' δ ρ = answer (shown (path-route? ρ (route-after δ (route o [] γ))))
  after 'a' δ ρ = quick-text (Landed.ask-tried k m o [] γ δ (go-on ρ))
  after 'w' δ ρ = quick-text (ask-path k m o [] γ δ ρ)
  after 'e' δ ρ = Search.after k m o γ 'e' δ
  after 'z' δ ρ = Search.after k m o γ 'z' δ
  after 'o' δ ρ = Search.after k m o γ 'o' δ
  after _   δ ρ = bad

  asked : Char → List Char → List Char → String
  asked w ds ps = by (decide-by ds ks) (decide-by ps ks)
    where
    ks = keys-in (route o [] γ)
    by : Maybe Decisions → Maybe Decisions → String
    by (just δ) (just ρ) = after w δ ρ
    by _        _        = bad

-- The numbers arrive with the last one first.
respond : Char → Char → List Char → List Char → Maybe (List Nat) → String
respond q w ds ps (just (m ∷ k ∷ c ∷ b ∷ _ ∷ t ∷ [])) = by q
  where
  two : Envᴸ (∅ ▸ nat ▸ nat)
  two = weighed-args b t
  by : Char → String
  by 'd' = asked k m weighed-offer two w ds ps
  by 'c' = asked k m change-offer (change-args t b c) w ds ps
  by 'b' = asked k m bundle-offer (change-args b t c) w ds ps
  by 'x' = asked k m crossed-offer (tt , numᴸ t) w ds ps
  by 'r' = asked k m kept-and-read-offer two w ds ps
  by 'k' = asked k m kept-only-offer two w ds ps
  by _   = bad
respond _ _ _ _ _ = bad

line : List Char → String
line []           = ""
line (q ∷ [])     = bad
line (q ∷ w ∷ cs) = decisions cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  path : List Char → List Char → List Char → String
  path []         ds ps = bad
  path (' ' ∷ cs) ds ps = respond q w ds (back ps []) (numbers 6 (' ' ∷ cs) [])
  path (c ∷ cs)   ds ps = path cs ds (c ∷ ps)
  decisions : List Char → List Char → String
  decisions []         ds = bad
  decisions ('/' ∷ cs) ds = path cs (back ds []) []
  decisions (c ∷ cs)   ds = decisions cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
