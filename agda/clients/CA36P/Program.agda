{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A request is a question, a way, digits for decisions, a slash and five numbers: t, b, c, the solver's budget and the fuel.
-- Digits are as in CA30Q.Program, one for each key of the draws: open, first side, second side. The questions are CA34P.Program's, and
--   e   `bundle` after CA35A's answer "y isn't x", by the derived names, and then after the digits
--   y   `change` with t or 1 due, a choice. A digit decides that choice. Only for the ways after computed, and o
-- The ways, first with the number and then as computed:
--   s c   settled with the path that always goes on        f d   what is known before that
--   h     CA31Q's client, 9 probes                         g G   GivenAmount's client after decisions
--   u v   what that one knows at once
-- And landed ones:   S   CA31B's `settle-tried`      F   CA28O's `ask-tried-after`      i   CA19F.GivenAmount, which takes no decisions
--   k   how many keys the draws have after the decisions     o   the ordinary search
module CA36P.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Outcome ; Decisions ; Supply ; search)
open import Kics.Types using (Pairᴸ ; choiceᴺ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx ; ∅ ; _▸_ ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers ; lines)
import CA19F.GivenAmount as Given
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; hints-for ; plain ; tree)
open import CA19F.Program using (at-test)
open import CA19F.Queries using (bundle-offer ; change-offer)
open import CA24P.Package using (without-reason)
open import CA28O.Preset using (resolve-point)
open import CA28O.Use using (ask-tried-after)
open import CA28O.Way using (all-on)
open import CA29Q.Program using (bad ; decide-by ; keys-in)
open import CA30Q.Desk using (Posed)
open import CA30Q.Program using (settled-text ; first-text)
open import CA31B.Settle using (settle-tried)
open import CA34P.Program using (given-by ; number ; size-of)
open import CA34P.Questions using (Given ; given)
open import CA34Q.Mapped using (derived-names) renaming (numbers to of-bundle)
open import CA35A.Controls using (not-equal)
open import CA35P.Skip using (at-end ; gathered-but)
import CA36P.Caller as Now
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) (a : Now.Amount o γ) (k m : Nat) where

  reply : Char → Decisions → String
  reply w δ = by w
    where
    all-keys : Offer e f → String
    all-keys (checked p)  = number (size-of (gathered-but (resolve-point δ (at-test (Package.program p) [] γ)) (at-end (Package.program p) (Package.owed p) [] γ)))
    all-keys (ordinary _) = "p\n"
    by : Char → String
    by 's' = settled-text (Now.settle k m o [] γ a δ all-on)
    by 'c' = settled-text (Now.settle k m o [] γ Now.computed δ all-on)
    by 'f' = first-text (without-reason (Now.first k m o [] γ a δ all-on))
    by 'd' = first-text (without-reason (Now.first k m o [] γ Now.computed δ all-on))
    by 'h' = settled-text (Now.hunt k m o [] γ a δ 9 1 all-on)
    by 'g' = settled-text (Now.ask-after k m o [] γ a δ)
    by 'G' = settled-text (Now.ask-after k m o [] γ Now.computed δ)
    by 'u' = first-text (Now.quick-after k m o [] γ a δ)
    by 'v' = first-text (Now.quick-after k m o [] γ Now.computed δ)
    by 'S' = settled-text (settle-tried k m o [] γ δ all-on)
    by 'F' = first-text (without-reason (ask-tried-after k m o [] γ δ all-on))
    by 'i' = settled-text (Given.ask k m o [] γ a)
    by 'k' = all-keys o
    by 'o' = settled-text (search m δ (tree o [] γ))
    by _   = bad

  -- The keys of the draws, without a look at the amount
  its-keys : List ID
  its-keys = by o
    where
    by : Offer e f → List ID
    by (checked p)  = gathered-but (at-test (Package.program p) [] γ) (at-end (Package.program p) (Package.owed p) [] γ)
    by (ordinary _) = keys-in plain (tree o [] γ)

  after : Char → Decisions → Maybe Decisions → String
  after w before nothing  = bad
  after w before (just δ) = reply w (before ++ δ)

  by-digits : Char → Decisions → List Char → String
  by-digits w before [] = reply w before
  by-digits w before ds = after w before (decide-by ds its-keys)

only-computed : Char → Bool
only-computed 'c' = true
only-computed 'd' = true
only-computed 'G' = true
only-computed 'v' = true
only-computed 'o' = true
only-computed _   = false

answered : Char → Char → List Char → Maybe (List Nat) → String
answered q w ds (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = by q
  where
  posed-by : Maybe Given → String
  posed-by nothing            = bad
  posed-by (just (given Q x)) = by-digits (Posed.offer Q) (Posed.args Q) (Now.number x) k m w [] ds
  open-amount : Bool → Maybe Decisions → String
  open-amount true (just δ) = reply change-offer (((tt , choiceᴺ [] (numᴸ t) (numᴸ 1)) , numᴸ b) , numᴸ c) Now.computed k m w δ
  open-amount _    _        = bad
  by : Char → String
  by 'e' = by-digits bundle-offer (of-bundle b t c) (Now.number (t , refl)) k m w (derived-names [] b t c not-equal) ds
  by 'y' = open-amount (only-computed w) (decide-by ds ([] ∷ []))
  by q   = posed-by (given-by q t b c)
answered _ _ _ _ = bad

request : List Char → String
request (q ∷ w ∷ cs) = digits cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  digits : List Char → List Char → String
  digits []         ds = bad
  digits ('/' ∷ cs) ds = answered q w (back ds []) (numbers 5 cs [])
  digits (c ∷ cs)   ds = digits cs (c ∷ ds)
request _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
