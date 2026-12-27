{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26A, closed cases: the shorter list for the solver together with either evidence, on
-- the review's example. No way pays 1, because every sum is even.
module CA26A.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Report; Skip; Told; not-known; walked; visits; looked; skipped) renaming (it-is to told-is)
open import CA19F.Program using (keys-of)
open import CA19F.Package using (Route; hints-for; plain; route; tree)
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel; no-evidence; judge)
open import CA20F.Support using (support)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; report-with; ask-quick; ask)
open import CA22O.Controls using (each-way; all-are)
open import CA23Q.Use using (ask-quick-one; ask-one; verdict-alone)
open import CA26A.Queries
open import CA26A.Right

given : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
given t n a = ((tt , numᴸ t) , numᴸ n) , numᴸ a

here-is : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
here-is = given 1 2 2

at-behind : Route
at-behind = route behind-offer [] here-is

x₀ x₁ y₀ : ID
x₀ = false ∷ false ∷ []
x₁ = false ∷ true ∷ false ∷ false ∷ []
y₀ = false ∷ false ∷ true ∷ []

------------------------------------------------------------------------
-- 1. What the clients say, with fuel 1

-- CA19F, and what is true
landed : (k : Nat) → List (Nat × Nat) × Told
landed k = Landed.ask-quick k 1 behind-offer [] here-is

the-truth : (search 1 [] (tree behind-offer [] here-is) ≡ outcome [] cut) × (search 3 [] (tree behind-offer [] here-is) ≡ outcome [] exhausted)
the-truth = refl , refl

-- The sum's keys for the solver: CA20F, and CA23Q with none, one or both of its indexes
short : (k : Nat) → Evidence → List (Nat × Nat) × Verdict
short k v = ask-quick k 1 v behind-offer [] here-is

indexed : (k : Nat) → Evidence → List (List (Nat × Nat) × Verdict)
indexed k v = each-way λ x → ask-quick-one k 1 x v behind-offer [] here-is

not-told : List (Nat × Nat) × Verdict
not-told = [] , unknown too-little-fuel

-- Budget 2: CA19F knows the cut, and the shorter list doesn't, whatever the evidence.
budget-two : (landed 2 ≡ ([] , told-is cut)) × (short 2 all-draws ≡ not-told) × (short 2 the-sum's ≡ not-told)
           × (indexed 2 all-draws ≡ all-are not-told) × (indexed 2 the-sum's ≡ all-are not-told)
budget-two = refl , refl , refl , refl , refl

-- Budget 3: nobody knows it.
budget-three : (landed 3 ≡ ([] , not-known)) × (short 3 all-draws ≡ not-told) × (short 3 the-sum's ≡ not-told)
             × (indexed 3 all-draws ≡ all-are not-told) × (indexed 3 the-sum's ≡ all-are not-told)
budget-three = refl , refl , refl , refl , refl

-- Budget 1: everybody does.
budget-one : (landed 1 ≡ ([] , told-is cut)) × (indexed 1 all-draws ≡ all-are ([] , it-is cut)) × (indexed 1 the-sum's ≡ all-are ([] , it-is cut))
budget-one = refl , refl , refl

-- The verdict alone
alone-too : (each-way (λ x → verdict-alone 2 1 x all-draws behind-offer [] here-is) ≡ all-are (unknown too-little-fuel))
          × (each-way (λ x → verdict-alone 2 1 x the-sum's behind-offer [] here-is) ≡ all-are (unknown too-little-fuel))
alone-too = refl , refl

-- Settled, all are right.
settled : (Landed.ask 2 1 behind-offer [] here-is ≡ outcome [] cut) × (Landed.ask 3 1 behind-offer [] here-is ≡ outcome [] cut)
        × (ask 2 1 the-sum's behind-offer [] here-is ≡ outcome [] cut)
        × (each-way (λ x → ask-one 2 1 x all-draws behind-offer [] here-is) ≡ all-are (outcome [] cut))
        × (each-way (λ x → ask-one 2 1 x the-sum's behind-offer [] here-is) ≡ all-are (outcome [] cut))
        × (each-way (λ x → ask-one 3 1 x the-sum's behind-offer [] here-is) ≡ all-are (outcome [] cut))
settled = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. What the solver walks, for three orders of the same three keys

lists : Route → List ID × List ID
lists (hints-for _ P) = keys-of P , support P
lists plain           = [] , []

two-lists : lists at-behind ≡ ((x₀ ∷ x₁ ∷ y₀ ∷ []) , (y₀ ∷ x₀ ∷ x₁ ∷ []))
two-lists = refl

-- The fuel and the decisions of each skipped subtree
places : {n : Nat} → List (Skip n (Nat × Nat)) → List (Nat × Decisions)
places []       = []
places (u ∷ us) = (Skip.fuel u , Skip.decisions u) ∷ places us

record Walk : Set where
  constructor walk
  field
    nodes constraints : Nat
    status-there      : Status
    skips             : List (Nat × Decisions)
    by-either         : Verdict × Verdict

walk-with : List ID → Nat → Route → Walk
walk-with ks k (hints-for t P) = walk (visits R) (looked R) (walked R) (places (skipped R)) (judge (just (keys-of P)) R , judge (just (support P)) R)
  where R = report-with k 1 ks t P
walk-with ks k plain           = walk 0 0 cut [] (it-is cut , it-is cut)

both-unknown both-cut : Verdict × Verdict
both-unknown = unknown too-little-fuel , unknown too-little-fuel
both-cut     = it-is cut , it-is cut

-- After `y = 0` nothing can be paid any more. The solver is told so by two constraints about
-- the first key of its list, and before them comes the decision of `y₀`. With `y₀` first the
-- second constraint clashes with that decision. With `x₀` first only the third one clashes.
walks-two : (walk-with (x₀ ∷ x₁ ∷ y₀ ∷ []) 2 at-behind ≡ walk 3 10 cut ((0 , (y₀ , true) ∷ []) ∷ []) both-cut)
          × (walk-with (y₀ ∷ x₀ ∷ x₁ ∷ []) 2 at-behind ≡ walk 2 10 exhausted ((0 , (y₀ , false) ∷ []) ∷ (0 , (y₀ , true) ∷ []) ∷ []) both-unknown)
          × (walk-with (x₀ ∷ y₀ ∷ x₁ ∷ []) 2 at-behind ≡ walk 3 10 cut ((0 , (y₀ , true) ∷ []) ∷ []) both-cut)
walks-two = refl , refl , refl

-- A budget of three finds it in every order.
walks-three : (walk-with (x₀ ∷ x₁ ∷ y₀ ∷ []) 3 at-behind ≡ walk 2 10 exhausted ((0 , (y₀ , false) ∷ []) ∷ (0 , (y₀ , true) ∷ []) ∷ []) both-unknown)
            × (walk-with (y₀ ∷ x₀ ∷ x₁ ∷ []) 3 at-behind ≡ walk 2 9 exhausted ((0 , (y₀ , false) ∷ []) ∷ (0 , (y₀ , true) ∷ []) ∷ []) both-unknown)
            × (walk-with (x₀ ∷ y₀ ∷ x₁ ∷ []) 3 at-behind ≡ walk 2 10 exhausted ((0 , (y₀ , false) ∷ []) ∷ (0 , (y₀ , true) ∷ []) ∷ []) both-unknown)
walks-three = refl , refl , refl

------------------------------------------------------------------------
-- 3. The theorem here: the two kinds of evidence are two orders of one list.

one-list : ReadsAll at-behind
one-list = swap then keep swap

-- So no budget, fuel or index makes them differ on this query.
no-difference : (k m : Nat) → ask-quick k m all-draws behind-offer [] here-is ≡ ask-quick k m the-sum's behind-offer [] here-is
no-difference k m = one-evidence k m behind-offer [] here-is one-list

------------------------------------------------------------------------
-- 4. A key that is listed twice is counted twice. Such a list isn't a rearrangement, and the
-- verdict of the same report changes, though both lists have the same keys.

repeated : Nat → Nat → Route → Verdict × Verdict
repeated k m (hints-for t P) = judge (just (y₀ ∷ x₀ ∷ x₁ ∷ [])) R , judge (just (y₀ ∷ x₀ ∷ x₁ ∷ x₁ ∷ [])) R
  where R = report-with k m (support P) t P
repeated k m plain           = it-is cut , it-is cut

counted-twice : repeated 99 3 at-behind ≡ (it-is exhausted , unknown too-little-fuel)
counted-twice = refl

------------------------------------------------------------------------
-- 5. A neighbour where the evidence does matter: `wider` draws a number that its sum doesn't
-- read. Then the shorter list with the sum's evidence knows more than CA19F.

evidence-matters : (Landed.ask-quick 99 6 wider-offer [] (four 9 3 4 2) ≡ ([] , not-known))
                 × (ask-quick 99 6 all-draws wider-offer [] (four 9 3 4 2) ≡ not-told)
                 × (ask-quick 99 6 the-sum's wider-offer [] (four 9 3 4 2) ≡ ([] , it-is exhausted))
evidence-matters = refl , refl , refl
