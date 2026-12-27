{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A, closed cases of CA19F's and CA20F's users as they landed. The arguments were
-- found by a search in Python. What is known was computed by Agda and is recorded here.
module CA25A.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Report; Skip; Told; not-known; visits; looked; skipped) renaming (it-is to told-is)
open import CA19F.Program using (keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route)
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer; weighed-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Queries using (carried-offer)
open import CA20F.Support using (support)
open import CA20F.Use using (all-draws; none)
import CA20F.Use as Short
open import CA25A.Use
open import CA25A.Right
open import CA25A.Queries

------------------------------------------------------------------------
-- How a case is read

ways : Ctx
ways = ∅ ▸ nat ▸ nat ▸ nat

given : Nat → Nat → Nat → Envᴸ ways
given t n a = ((tt , numᴸ t) , numᴸ n) , numᴸ a

lists : Route → List ID × List ID × List ID
lists (hints-for _ P) = keys-of P , support P , safe-keys P
lists plain           = [] , [] , []

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (γ : Envᴸ Δ) where

  -- What CA19F tells, what CA20F's verdict is, and what it is with one key more
  known : Told × Verdict × Verdict
  known = snd (Landed.ask-quick k m o [] γ) , snd (Short.ask-quick k m all-draws o [] γ) , snd (ask-safe k m all-draws o [] γ)

lost all-cut all-exhausted all-unknown : Told × Verdict × Verdict
lost          = told-is cut , unknown too-little-fuel , it-is cut
all-cut       = told-is cut , it-is cut , it-is cut
all-exhausted = told-is exhausted , it-is exhausted , it-is exhausted
all-unknown   = not-known , unknown too-little-fuel , unknown too-little-fuel

-- The decisions before each skipped subtree, and the fuel there
places-of : {n : Nat} → List (Skip n (Nat × Nat)) → List (Decisions × Nat)
places-of []       = []
places-of (u ∷ us) = (Skip.decisions u , Skip.fuel u) ∷ places-of us

-- Nodes, constraints and skipped subtrees, for the three lists of keys
walks : Nat → Nat → Route → List (Nat × Nat × List (Decisions × Nat))
walks k m (hints-for t P) = row (Landed.report-at k m t P) ∷ row (Short.report-with k m (support P) t P) ∷ row (safe-report k m t P) ∷ []
  where
  row : {n : Nat} → Report n (Nat × Nat) → Nat × Nat × List (Decisions × Nat)
  row r = visits r , looked r , places-of (skipped r)
walks k m plain = []

------------------------------------------------------------------------
-- 1. The conjecture is false, for each of the budgets 1 to 4. The query draws `x` before `y`
-- and pays `y + y + x`, so the sum reads the key of `y` first.

loses-one : known 1 1 late-twice-offer (given 3 1 2) ≡ lost
loses-one = refl

loses-two : known 2 1 late-offer (given 1 2 2) ≡ lost
loses-two = refl

loses-three : known 3 1 late-offer (given 1 4 2) ≡ lost
loses-three = refl

loses-four : known 4 1 late-offer (given 1 6 2) ≡ lost
loses-four = refl

x₀ x₁ y₀ : ID
x₀ = false ∷ false ∷ []
x₁ = false ∷ true ∷ false ∷ false ∷ []
y₀ = false ∷ false ∷ true ∷ []

two-lists : lists (route late-offer [] (given 1 2 2)) ≡ ((x₀ ∷ x₁ ∷ y₀ ∷ []) , (y₀ ∷ x₀ ∷ x₁ ∷ []) , (x₀ ∷ y₀ ∷ x₁ ∷ []))
two-lists = refl

-- Where the solvers part. No way pays 1. After `y = 2` both see it. After `y = 0` the
-- constraint that can't hold is about `x₀` in the one solver and about `y₀`, which is just
-- decided, in the other. With two constraints in a check only the second one refutes the
-- branch. The first one walks into it and finds its cut.
where-they-part : walks 2 1 (route late-offer [] (given 1 2 2)) ≡
    (3 , 10 , ((y₀ , true) ∷ [] , 0) ∷ [])
  ∷ (2 , 10 , ((y₀ , false) ∷ [] , 0) ∷ ((y₀ , true) ∷ [] , 0) ∷ [])
  ∷ (3 , 10 , ((y₀ , true) ∷ [] , 0) ∷ []) ∷ []
where-they-part = refl

-- The settled outcome and the answers are right all the same.
settles-right : (Short.ask 2 1 all-draws late-offer [] (given 1 2 2) ≡ outcome [] cut) × (Landed.ask 2 1 late-offer [] (given 1 2 2) ≡ outcome [] cut)
settles-right = refl , refl

------------------------------------------------------------------------
-- 2. Neighbours that lose nothing

-- One step of the budget more or less, with the same query. With a larger budget CA19F
-- refutes the branch too, and then it doesn't know the status either.
less-budget : known 1 1 late-offer (given 1 2 2) ≡ all-cut
less-budget = refl

more-budget : known 3 1 late-offer (given 1 2 2) ≡ all-unknown
more-budget = refl

-- An exhausted budget: no check refutes anything, so nothing is skipped.
no-budget : (known 0 1 late-offer (given 1 2 2) ≡ all-cut) × (walks 0 1 (route late-offer [] (given 1 2 2)) ≡ (5 , 0 , []) ∷ (5 , 0 , []) ∷ (5 , 0 , []) ∷ [])
no-budget = refl , refl

-- Fuel for all keys, so there is evidence for every skipped subtree
enough-fuel : known 2 3 late-offer (given 1 2 2) ≡ all-exhausted
enough-fuel = refl

-- The draws in the other order: both lists begin with the same key.
other-order : known 2 1 early-offer (given 1 2 2) ≡ all-unknown
other-order = refl

other-order-cut : known 2 1 early-offer (given 2 2 2) ≡ all-cut
other-order-cut = refl

------------------------------------------------------------------------
-- 3. Unused and carried draws. `w` is drawn first, and the sum doesn't read it. Then even
-- this order loses, whether the answer has `w` or not.

unused-draw : known 2 1 spare-offer (given 1 2 2) ≡ lost
unused-draw = refl

carried-draw : known 2 1 shown-offer (given 1 2 2) ≡ lost
carried-draw = refl

-- CA19F's and CA20F's own queries with such a draw, where the budget is enough
landed-draws : (known 99 6 wider-offer ((((tt , numᴸ 4) , numᴸ 0) , numᴸ 4) , numᴸ 2) ≡ all-exhausted)
             × (known 99 6 wider-offer ((((tt , numᴸ 4) , numᴸ 3) , numᴸ 4) , numᴸ 2) ≡ all-unknown)
             × (known 99 9 carried-offer ((((tt , numᴸ 4) , numᴸ 3) , numᴸ 4) , numᴸ 2) ≡ all-exhausted)
landed-draws = refl , refl , refl

------------------------------------------------------------------------
-- 4. A dependent draw that repeats the keys of the first

repeated-keys : (known 1 4 weighed-offer ((tt , numᴸ 4) , numᴸ 11) ≡ all-exhausted) × (known 1 2 weighed-offer ((tt , numᴸ 4) , numᴸ 11) ≡ all-cut)
repeated-keys = refl , refl

------------------------------------------------------------------------
-- 5. No evidence. Then CA20F knows only what the walk shows, and more keys don't help.

without-evidence : (snd (Landed.ask-quick 2 3 late-offer [] (given 1 2 2)) ≡ told-is exhausted)
                 × (snd (Short.ask-quick 2 3 none late-offer [] (given 1 2 2)) ≡ unknown no-evidence)
                 × (snd (ask-safe 2 3 none late-offer [] (given 1 2 2)) ≡ unknown no-evidence)
without-evidence = refl , refl , refl

------------------------------------------------------------------------
-- 6. The theorem at closed cases, by each of its conditions

by-first : snd (Short.ask-quick 2 1 all-draws early-offer [] (given 2 2 2)) ≡ it-is cut
by-first = never-lost 2 1 early-offer [] (given 2 2 2) (same-first refl) cut refl

by-budget : snd (Short.ask-quick 4 1 all-draws late-offer [] (given 2 2 2)) ≡ it-is cut
by-budget = never-lost 4 1 late-offer [] (given 2 2 2) (budget tt tt) cut refl

-- `x` and `y` are 0 without a choice, and `w` has three keys.
by-no-keys : snd (Short.ask-quick 1 3 all-draws wider-offer [] ((((tt , numᴸ 1) , numᴸ 3) , numᴸ 0) , numᴸ 0)) ≡ it-is exhausted
by-no-keys = never-lost 1 3 wider-offer [] ((((tt , numᴸ 1) , numᴸ 3) , numᴸ 0) , numᴸ 0) (no-keys refl) exhausted refl

-- With less fuel the shorter list even gains the verdict: it has nothing to skip there.
gains : (snd (Landed.ask-quick 1 0 wider-offer [] ((((tt , numᴸ 1) , numᴸ 3) , numᴸ 0) , numᴸ 0)) ≡ not-known)
      × (snd (Short.ask-quick 1 0 all-draws wider-offer [] ((((tt , numᴸ 1) , numᴸ 3) , numᴸ 0) , numᴸ 0)) ≡ it-is exhausted)
gains = refl , refl

-- With one key more no condition is needed. This is a counterexample of section 1.
by-one-key : snd (ask-safe 2 1 all-draws late-offer [] (given 1 2 2)) ≡ it-is cut
by-one-key = refl

one-key-in-general : (k m : Nat) (γ : Envᴸ ways) → without-reason k m (ask-safe k m all-draws late-offer [] γ) ≡ Landed.ask-quick k m late-offer [] γ
one-key-in-general k m γ = safe-same k m late-offer [] γ
