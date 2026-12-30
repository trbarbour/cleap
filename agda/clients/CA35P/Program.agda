{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A request is a question, a way, a slash and seven numbers, as in CA34P.Program: t, b, c, the solver's budget, the
-- fuel, and two that only CA32Q's client reads. The ways of this step:
--   T   settled, with the number and the short gathering            U   what is known at once
--   V   settled, with the amount handed over as computed            v   what is known at once
--   I   behind CA34P's route: how many keys the installed gathering finds, up to its end
--   J   behind it: how many keys this step's gathering finds        u   the installed client at once
--   c, N, O, P, o and the others as in CA34P.Program: the installed client with its own route and with CA34P's, the two routes
--   alone, and the ordinary search
-- Two questions more, both `change` with an amount that isn't given as a number, for the ways V, v, c, u and o:
--   h   half of 2t, worked out in the source language               y   t or 1, a choice
module CA35P.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Outcome ; search)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅ ; _▸_ ; nat)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers ; lines)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; hints-for ; plain ; Route ; tree)
open import CA19F.Program using (Point ; at-test)
open import CA19F.Queries using (change-offer)
open import CA22O.Use using (draw-keys)
open import CA29Q.Program using (bad)
open import CA30Q.Desk using (Posed)
open import CA30Q.Program using (settled-text ; first-text)
open import CA34P.Program using (given-by ; size-of ; number ; kind)
import CA34P.Program as Before
open import CA34P.Questions using (Given ; given)
open import CA34P.Target using (Target ; route-with)
open import CA35P.Controls using (half)
import CA35P.Skip as Skip
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

-- Nothing for a way that isn't this step's
respond : Char → Given → (k m : Nat) → Maybe String
respond w (given Q x) k m = by w
  where
  open Posed Q
  behind-route : Route → String
  behind-route (hints-for _ P) = number (size-of (draw-keys true P))
  behind-route plain           = kind plain
  but-one : {e : _} {f : _} → Offer e f → Envᴸ scope → String
  but-one (checked p)  γ = number (size-of (Skip.gathered-but (at-test (Package.program p) [] γ) (Skip.at-end (Package.program p) (Package.owed p) [] γ)))
  but-one (ordinary _) γ = kind plain
  by : Char → Maybe String
  by 'T' = just (settled-text (Skip.ask k m offer [] args (Skip.number x)))
  by 'U' = just (first-text (Skip.ask-quick k m offer [] args (Skip.number x)))
  by 'V' = just (settled-text (Skip.ask k m offer [] args Skip.computed))
  by 'v' = just (first-text (Skip.ask-quick k m offer [] args Skip.computed))
  by 'u' = just (first-text (Installed.ask-quick k m offer [] args))
  by 'I' = just (behind-route (route-with offer [] args x))
  by 'J' = just (but-one offer args)
  by _   = nothing

without-number : Char → Natᴸ → (b c k m : Nat) → String
without-number w a b c k m = by w
  where
  γ : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  γ = ((tt , a) , numᴸ b) , numᴸ c
  by : Char → String
  by 'V' = settled-text (Skip.ask k m change-offer [] γ Skip.computed)
  by 'v' = first-text (Skip.ask-quick k m change-offer [] γ Skip.computed)
  by 'c' = settled-text (Installed.ask k m change-offer [] γ)
  by 'u' = first-text (Installed.ask-quick k m change-offer [] γ)
  by 'o' = settled-text (search m [] (tree change-offer [] γ))
  by _   = bad

double : Nat → Nat
double zero    = zero
double (suc n) = suc (suc (double n))

-- The numbers arrive with the last one first.
mine : Char → Char → Maybe (List Nat) → Maybe String
mine q w (just (r ∷ n ∷ m ∷ k ∷ c ∷ b ∷ t ∷ [])) = by q
  where
  posed-by : Maybe Given → Maybe String
  posed-by nothing  = nothing
  posed-by (just G) = respond w G k m
  by : Char → Maybe String
  by 'h' = just (without-number w (half (numᴸ (double t))) b c k m)
  by 'y' = just (without-number w (choiceᴺ [] (numᴸ t) (numᴸ 1)) b c k m)
  by q   = posed-by (given-by q t b c)
mine _ _ _ = nothing

request : List Char → String
request l@(q ∷ w ∷ '/' ∷ cs) = or-before (mine q w (numbers 7 cs []))
  where
  or-before : Maybe String → String
  or-before (just s) = s
  or-before nothing  = Before.request l
request l = Before.request l

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
