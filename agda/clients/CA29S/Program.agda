{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask, perhaps
-- some decisions, and six numbers: four of the query, the solver's budget and the fuel.
--
--   d t 0 b 0   CA19F's `weighed`      c t 0 b c   CA11H's `change`      b t 0 b c   CA19F's `bundle`
--   x t 0 0 0   `crossed`              r t 0 b 0   `kept-and-read`       k t 0 b 0   `kept-only`
--
--   c  this step's client with the witness for `weighed`
--   a  this step's client, trying the path that always goes on
--   n  CA28O's client, trying the same path
--   v  is the path that goes on a witness while the decisions are not yet taken?
--   e, z and o are CA28O's: the evidence alone, a second search where it doesn't know, and
--   the ordinary search
--
-- The decisions are written as in CA28O.Program.
module CA29S.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Supply; ID; Decisions; Tree)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Offer; Route; route; tree)
open import CA19F.Queries using (change-offer; bundle-offer; weighed-offer)
open import CA27B.Numbers using (go-on)
open import CA28O.Chains using (change-args)
open import CA28O.Preset
open import CA28O.Program using (bad; quick-text; whole-text; decide-by; keys-in)
import CA28O.Program as Landed
open import CA28O.Way using (all-on)
open import CA29S.Controls using (accepted)
open import CA29S.Queries
open import CA29S.Use
open import CA29S.Weighed using (weighed-args; ask-weighed)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

answer : Bool → String
answer true  = "yes\n"
answer false = "no\n"

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) where

  -- `certain` is what a witness for all decisions gives, if there is one.
  after : Char → Decisions → Maybe (Decisions → Outcome (Nat × Nat)) → String
  after 'c' δ (just certain) = whole-text (certain δ)
  after 'c' δ nothing        = bad
  after 'a' δ _ = quick-text (ask-tried k m o [] γ δ all-on)
  after 'n' δ _ = Landed.after k m o γ 'a' δ
  after 'v' δ _ = answer (accepted δ (go-on δ) (route o [] γ))
  after 'e' δ _ = Landed.after k m o γ 'e' δ
  after 'z' δ _ = Landed.after k m o γ 'z' δ
  after 'o' δ _ = Landed.after k m o γ 'o' δ
  after _   δ _ = bad

  asked : Char → List Char → Maybe (Decisions → Outcome (Nat × Nat)) → String
  asked w ds c = by (decide-by ds (keys-in (route o [] γ)))
    where
    by : Maybe Decisions → String
    by nothing  = bad
    by (just δ) = after w δ c

-- The numbers arrive with the last one first.
respond : Char → Char → List Char → Maybe (List Nat) → String
respond q w ds (just (m ∷ k ∷ c ∷ b ∷ _ ∷ t ∷ [])) = by q
  where
  two : Envᴸ (∅ ▸ nat ▸ nat)
  two = weighed-args b t
  by : Char → String
  by 'd' = asked k m weighed-offer two w ds (just λ δ → ask-weighed δ b t k m)
  by 'c' = asked k m change-offer (change-args t b c) w ds nothing
  by 'b' = asked k m bundle-offer (change-args b t c) w ds nothing
  by 'x' = asked k m crossed-offer (tt , numᴸ t) w ds nothing
  by 'r' = asked k m kept-and-read-offer two w ds nothing
  by 'k' = asked k m kept-only-offer two w ds nothing
  by _   = bad
respond _ _ _ _ = bad

line : List Char → String
line []           = ""
line (q ∷ [])     = bad
line (q ∷ w ∷ cs) = split cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond q w (back ds []) (numbers 6 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
