{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P, the part that runs: a query whose target the caller gave as a number keeps that number. CA19F's
-- route gets the target as a number of the source language, `numᴸ t`, one constructor for each unit, and
-- `numeral?` reads all of it to have `t` again. Here `t` comes along with a proof that it is that number, and so
-- nothing is read. Everything behind the route is as before: CA32Q's client, CA23Q's and the installed one.
module CA34P.Target where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ ; valueᴸ)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; Route ; hints-for ; plain ; tree)
open import CA19F.Program using (at-test)
open import CA20F.Use using (the-sum's)
open import CA23Q.Use using (whole-one)
open import CA24P.Package using (both-indexes)
open import CA28O.Preset using (route-after ; tree-after)
open import CA32Q.Join using (capped)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  -- The number that an offer's target stands for. Without a package nobody asks for it.
  Target : Offer e f → Envᴸ Δ → Set
  Target (checked p)  γ = Σ Nat λ n → valueᴸ (Package.owed p) γ ≡ numᴸ n
  Target (ordinary _) γ = ⊤

  route-with : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Target o γ → Route
  route-with (checked p)  s γ (n , _) = hints-for n (at-test (Package.program p) s γ)
  route-with (ordinary _) s γ _       = plain

  module _ (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (t : Target o γ) where

    -- CA32Q's client: so many probes, this credit, a guide, and decisions that are taken first
    ask-capped-with : (n c : Nat) → Assignment → Decisions → Outcome (Nat × Nat)
    ask-capped-with n c g δ = capped k m n c g (route-after δ (route-with o s γ t)) (tree-after δ (tree o s γ))

    -- CA23Q's, which settles its report at once
    ask-one-with : Outcome (Nat × Nat)
    ask-one-with = whole-one k m both-indexes the-sum's (route-with o s γ t) (tree o s γ)

    -- The installed one
    ask-installed-with : Outcome (Nat × Nat)
    ask-installed-with = Installed.whole k m (route-with o s γ t) (tree o s γ)
