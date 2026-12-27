{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26B, closed cases of CA19F's and CA20F's users as they landed, on generated
-- queries. They were found by reasoning and tried in Python. What is known was computed by
-- Agda.
module CA26B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Report; Skip; Told; not-known; visits; skipped) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Program using (keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Package as Landed
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA20F.Use using (all-draws; the-sum's; report-on; ask-quick; ask)
open import CA26B.Queries
open import CA26B.Right

------------------------------------------------------------------------
-- How a case is read

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (γ : Envᴸ Δ) where

  -- CA19F, then CA20F with the evidence of all draws and with the sum's
  known : Told × Verdict × Verdict
  known = snd (Landed.ask-quick k m o [] γ) , snd (ask-quick k m all-draws o [] γ) , snd (ask-quick k m the-sum's o [] γ)

  -- The keys of all draws and of the sum, and for both solvers the nodes and the skips
  walks : (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
  walks = by (route o [] γ)
    where
    count : {A : Set} → List A → Nat
    count []       = 0
    count (_ ∷ us) = suc (count us)
    row : {n : Nat} → Report n (Nat × Nat) → Nat × Nat
    row R = visits R , count (skipped R)
    by : Route → (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
    by (hints-for t P) = (size (keys-of P) , size (support P)) , row (Landed.report-at k m t P) , row (report-on k m t P)
    by plain           = (0 , 0) , (0 , 0) , (0 , 0)

  -- The settled status: CA19F's, CA20F's twice, and the ordinary search's
  settled : Status × Status × Status × Status
  settled = status (Landed.ask k m o [] γ) , status (ask k m all-draws o [] γ) , status (ask k m the-sum's o [] γ) , status (search m [] (tree o [] γ))

lost lost-by-draws all-know none-knows all-cut : Told × Verdict × Verdict
lost          = told-is exhausted , unknown too-little-fuel , unknown too-little-fuel
lost-by-draws = told-is exhausted , unknown too-little-fuel , it-is exhausted
all-know      = told-is exhausted , it-is exhausted , it-is exhausted
none-knows    = not-known , unknown too-little-fuel , unknown too-little-fuel
all-cut       = told-is cut , it-is cut , it-is cut

all-end : Status × Status × Status × Status
all-end = exhausted , exhausted , exhausted , exhausted

-- Target 1, three parameters that are 0, `n` choices in `x`, and `y` is 0 or 1. All other
-- values of `x` are 3, which is too much. So `y = 1` and `x = 0`.
of : Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat)
of n = ((((tt , numᴸ 1) , numᴸ 0) , numᴸ n) , numᴸ 1) , numᴸ 3

------------------------------------------------------------------------
-- 1. The smallest case, with a budget and fuel of one, for `x + x = 0`. `x` asks for the key of
-- `c` twice. The unused draw isn't in the tree, and the evidence of all draws counts its key.

smallest : (known 1 1 nested-offer (tt , numᴸ 0) ≡ lost-by-draws) × (settled 1 1 nested-offer (tt , numᴸ 0) ≡ all-end)
smallest = refl , refl

smallest-walks : walks 1 1 nested-offer (tt , numᴸ 0) ≡ ((2 , 1) , (9 , 0) , (6 , 1))
smallest-walks = refl

-- Neighbours: one step more of the budget, of the fuel, and less of either
smallest-neighbours : (known 2 1 nested-offer (tt , numᴸ 0) ≡ (not-known , unknown too-little-fuel , it-is exhausted))
                    × (known 1 2 nested-offer (tt , numᴸ 0) ≡ all-know)
                    × (known 0 1 nested-offer (tt , numᴸ 0) ≡ all-know)
                    × (known 1 0 nested-offer (tt , numᴸ 0) ≡ all-cut)
smallest-neighbours = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. A larger budget doesn't help. With budgets of two and three: an unused draw, where only
-- the evidence of all draws loses, and a forked number, where both lose.

budget-two : (known 2 6 spare-offer (of 5) ≡ lost-by-draws) × (known 2 6 fork-offer (of 5) ≡ lost)
budget-two = refl , refl

budget-three : (known 3 17 spare-offer (of 16) ≡ lost-by-draws) × (known 3 17 fork-offer (of 16) ≡ lost)
budget-three = refl , refl

they-end : (settled 2 6 spare-offer (of 5) ≡ all-end) × (settled 2 6 fork-offer (of 5) ≡ all-end)
         × (settled 3 17 spare-offer (of 16) ≡ all-end) × (settled 3 17 fork-offer (of 16) ≡ all-end)
they-end = refl , refl , refl , refl

-- CA19F's solver skips nothing at all. The other one refutes one step earlier, and that is
-- before the last decision. There is one key more than fuel, on every way.
where-they-part : (walks 2 6 spare-offer (of 5) ≡ ((7 , 6) , (29 , 0) , (27 , 2))) × (walks 2 6 fork-offer (of 5) ≡ ((7 , 7) , (33 , 0) , (31 , 2)))
where-they-part = refl , refl

------------------------------------------------------------------------
-- 3. Neighbours that lose nothing

-- The budget: with one step less nothing is refuted in time, and with one more both refute.
other-budgets : (known 1 6 fork-offer (of 5) ≡ all-know) × (known 3 6 fork-offer (of 5) ≡ none-knows)
other-budgets = refl , refl

-- The shape: one choice more or less in `x`, with the fuel that belongs to it
other-shapes : (known 2 5 fork-offer (of 4) ≡ none-knows) × (known 2 7 fork-offer (of 6) ≡ all-know)
other-shapes = refl , refl

-- The fuel: enough for every key
enough-fuel : (known 2 7 fork-offer (of 5) ≡ all-know) × (known 2 7 spare-offer (of 5) ≡ all-know)
enough-fuel = refl , refl

-- The order: `y` is drawn first, so both lists begin with its key.
other-order : known 2 6 fork-first-offer (of 5) ≡ none-knows
other-order = refl

------------------------------------------------------------------------
-- 4. The theorem. One way that meets every key of the sum: any bit for `y`, and then `true`
-- until `x` ends.

straight : Nat → List Bool
straight zero    = true ∷ []
straight (suc n) = true ∷ straight n

one-way : OneWay (straight 5) the-sum's (route spare-offer [] (of 5)) (tree spare-offer [] (of 5))
one-way = tt

by-theorem : (k m : Nat) → snd (Landed.ask-quick k m spare-offer [] (of 5)) ≡ told-is exhausted → snd (ask-quick k m the-sum's spare-offer [] (of 5)) ≡ it-is exhausted
by-theorem k m = never-lost k m (straight 5) the-sum's spare-offer [] (of 5) one-way

-- In the two cases that lose, the longest way meets one key less than is counted.
one-short : (along (straight 5) [] (tree spare-offer [] (of 5)) ≡ 6) × (along (straight 5) [] (tree fork-offer [] (of 5)) ≡ 6)
one-short = refl , refl
