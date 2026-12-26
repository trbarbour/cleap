{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23Q, closed cases, with the answers written by hand; two rules that are wrong; and
-- two versions that are right and do too much, which only a count can tell.
module CA23Q.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Skip)
open import CA19F.Program using (Point)
open import CA19F.Package using (Route; hints-for; plain; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Judge
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; ask-quick)
open import CA20F.Queries using (carried-offer)
open import CA20F.Controls using (four; two)
open import CA22L.Judge using (has-fuel; says-once)
open import CA22O.Search
open import CA22O.Use
open import CA22O.Controls using (each-way; all-are)
open import CA23Q.Use
open import CA23Q.Right using (same-late)

asked : Evidence → (m : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat) → List (List (Nat × Nat) × Verdict)
asked v m γ = each-way λ x → ask-quick-one 99 m x v wider-offer [] γ

asked-alone : Evidence → (m : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat) → List Verdict
asked-alone v m γ = each-way λ x → verdict-alone 99 m x v wider-offer [] γ

three : List (Nat × Nat)
three = (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []

-- 1. Each reason. The sum has six keys, and all draws together have nine.
wider-says : (asked none      6 (four 4 3 4 2) ≡ all-are (three , unknown no-evidence))
           × (asked all-draws 6 (four 4 3 4 2) ≡ all-are (three , unknown too-little-fuel))
           × (asked the-sum's 6 (four 4 3 4 2) ≡ all-are (three , it-is exhausted))
           × (asked all-draws 9 (four 4 3 4 2) ≡ all-are (three , it-is exhausted))
wider-says = refl , refl , refl , refl

alone-says : (asked-alone none      6 (four 4 3 4 2) ≡ all-are (unknown no-evidence))
           × (asked-alone all-draws 6 (four 4 3 4 2) ≡ all-are (unknown too-little-fuel))
           × (asked-alone the-sum's 6 (four 4 3 4 2) ≡ all-are (it-is exhausted))
           × (asked-alone all-draws 9 (four 4 3 4 2) ≡ all-are (it-is exhausted))
alone-says = refl , refl , refl , refl

-- Nothing is skipped, and there is no fuel for the three unused keys.
nothing-skipped : (asked all-draws 0 (four 0 3 0 0) ≡ all-are ((0 , 0) ∷ [] , it-is exhausted))
                × (asked-alone all-draws 0 (four 0 3 0 0) ≡ all-are (it-is exhausted))
nothing-skipped = refl , refl

-- Refuted at the root, with fuel for five of the six keys: unknown at first, and cut when it is settled
refuted-at-once : (asked the-sum's 5 (four 9 0 4 2) ≡ all-are ([] , unknown too-little-fuel))
                × (each-way (λ x → ask-one 99 5 x the-sum's wider-offer [] (four 9 0 4 2)) ≡ all-are (outcome [] cut))
refuted-at-once = refl , refl

-- A key that is met twenty-eight times, a cut behind the guard, and no package
others-say : (each-way (λ x → ask-quick-one 99 4 x the-sum's weighed-offer [] (two 4 11)) ≡ all-are ((2 , 9) ∷ [] , it-is exhausted))
           × (each-way (λ x → ask-quick-one 99 3 x the-sum's carried-offer [] (four 2 3 2 1)) ≡ all-are ((2 , 3) ∷ [] , it-is cut))
           × (each-way (λ x → ask-quick-one 99 5 x the-sum's area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) ≡ all-are ((2 , 2) ∷ [] , it-is exhausted))
others-say = refl , refl , refl

-- 2. Two wrong rules. The first forgets to ask whether anything was skipped. The second
-- gives one reason for every unknown status.
module _ {n : Nat} {A : Set} where

  forgets-skips : Status → List (Skip n A) → Bool → Why → Verdict
  forgets-skips cut       us b y = it-is cut
  forgets-skips exhausted us b y = if-covered b y

one-reason : Bool → Verdict
one-reason b = if-covered b too-little-fuel

forgets-wrong : (forgets-skips {0} {Nat} exhausted [] false too-little-fuel ≡ unknown too-little-fuel)
              × (says-late {0} {Nat} exhausted [] false too-little-fuel ≡ it-is exhausted)
forgets-wrong = refl , refl

reason-wrong : (one-reason (has-fuel nothing 6) ≡ unknown too-little-fuel)
             × (snd (ask-quick 99 6 none wider-offer [] (four 4 3 4 2)) ≡ unknown no-evidence)
reason-wrong = refl , refl

-- 3. CA22L's order: the test is made also if nothing was skipped. Nobody sees it.
module _ (k m : Nat) (x : Indexes) (v : Evidence) where

  told-always : {n : Nat} → Priced → Made n (Nat × Nat) → List (Nat × Nat) × Verdict
  told-always js (made xs w us) = xs , says-once w (has-fuel js m) us (why js)

  always-with : Nat → Point → List ID → List (Nat × Nat) × Verdict
  always-with t P ks = told-always (counted (gathering x) v P ks) (made-on k m (solver x) ks t P)

  tests-always : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  tests-always (hints-for t P) T = always-with t P (sum-keys (gathering x) P)
  tests-always plain           T = quick-one k m x v plain T

  always-same : (r : Route) (T : Tree (Nat × Nat)) → quick-one k m x v r T ≡ tests-always r T
  always-same plain           T = refl
  always-same (hints-for t P) T = by (counted (gathering x) v P (sum-keys (gathering x) P)) (made-on k m (solver x) (sum-keys (gathering x) P) t P)
    where
    pair : {a b : Verdict} (xs : List (Nat × Nat)) → a ≡ b → (xs , a) ≡ (xs , b)
    pair xs refl = refl
    by : {n : Nat} (js : Priced) (R : Made n (Nat × Nat)) → told-late m js R ≡ told-always js R
    by js (made xs w us) = pair xs (same-late w us (has-fuel js m) (why js))

  -- A search for each part of the result
  answers-in : {n : Nat} → Made n (Nat × Nat) → List (Nat × Nat)
  answers-in (made xs _ _) = xs

  two-with : Nat → Point → List ID → List (Nat × Nat) × Verdict
  two-with t P ks = answers-in (made-on k m (solver x) ks t P) , snd (told-late m (counted (gathering x) v P ks) (made-on k m (solver x) ks t P))

  two-searches : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  two-searches (hints-for t P) T = two-with t P (sum-keys (gathering x) P)
  two-searches plain           T = quick-one k m x v plain T

  two-same : (r : Route) (T : Tree (Nat × Nat)) → two-searches r T ≡ quick-one k m x v r T
  two-same plain           T = refl
  two-same (hints-for t P) T = by (counted (gathering x) v P (sum-keys (gathering x) P)) (made-on k m (solver x) (sum-keys (gathering x) P) t P)
    where
    by : {n : Nat} (js : Priced) (R : Made n (Nat × Nat)) → (answers-in R , snd (told-late m js R)) ≡ told-late m js R
    by js (made _ _ _) = refl
