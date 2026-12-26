{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F, what a generator hands over with a query, and what its user does with it.
-- `Package e f` is a program in the syntax of CA19F.Program with two equations: its source
-- term is `e`, and its lifted program is `f` for every supply and all lifted arguments. An
-- `Offer` is a package, or the reason why there is none. The user runs either. Only a
-- package gives hints, and the ordinary search is always the reference.
--
-- A user imports CA19F.Client, whose functions give the same values faster (step CA24P).
module CA19F.Package where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import Agda.Builtin.String using (String)
open import CA15E.Prune
open import CA15E.Sound using (begin)
open import CA18B.Hints using (size; key; hinted)
open import CA19F.Program

private variable
  Δ : Ctx

record Package {Δ : Ctx} (e : Exp Δ (nat ⊗ nat)) (f : Supply → Curried Δ Pairᴸ) : Set where
  constructor package
  field
    program       : Program Δ
    owed          : Var Δ nat
    term-equation : e ≡ exp program owed
    tree-equation : (s : Supply) (γ : Envᴸ Δ) → apply Δ (f s) γ ≡ run program owed s γ

data Offer {Δ : Ctx} (e : Exp Δ (nat ⊗ nat)) (f : Supply → Curried Δ Pairᴸ) : Set where
  checked  : Package e f → Offer e f
  ordinary : (reason : String) → Offer e f

------------------------------------------------------------------------
-- The user. `Route` says which search a query gets.

data Route : Set where
  hints-for : (target : Nat) → Point → Route
  plain  : Route

route-for : Maybe Nat → Point → Route
route-for (just n) P = hints-for n P
route-for nothing  P = plain

module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  tree : Offer e f → Supply → Envᴸ Δ → Tree (Nat × Nat)
  tree _ s γ = observePair (apply Δ (f s) γ)

  route : Offer e f → Supply → Envᴸ Δ → Route
  route (checked p)  s γ = route-for (numeral? (valueᴸ (Package.owed p) γ)) (at-test (Package.program p) s γ)
  route (ordinary _) s γ = plain

module _ (k m : Nat) where

  report-at : (n : Nat) (P : Point) → Report (size (keys-of P)) (Nat × Nat)
  report-at n P = begin (size ks) (key ks) k m (hinted (Point.sum P) n (Point.numbers P) (Point.after P) ks)
    where ks = keys-of P

  -- The answers, and what is known of the status without a second search
  quick : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick (hints-for n P) T = found (report-at n P) , status-known (size (keys-of P)) (key (keys-of P)) k (report-at n P)
  quick plain        T = let o = search m [] T in answers o , it-is (status o)

  -- The whole outcome, with a second search where the status needs it
  whole : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole (hints-for n P) T = finish (size (keys-of P)) (key (keys-of P)) k (report-at n P)
  whole plain        T = search m [] T

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick : List (Nat × Nat) × Told
    ask-quick = quick (route o s γ) (tree o s γ)

    ask : Outcome (Nat × Nat)
    ask = whole (route o s γ) (tree o s γ)
