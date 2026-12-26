{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24P, closed cases of the private copy beside CA19F, with the answers written by
-- hand, and a wrong copy.
module CA24P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Controls using (four; two)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Queries using (carried-offer)
open import CA20F.Use using (none; all-draws; the-sum's)
open import CA22L.Judge using (has-fuel)
open import CA22O.Use using (draw-keys)
open import CA23Q.Use using (if-covered)
open import CA24P.Package

each-form : {A : Set} → (Form → A) → List A
each-form f = f same-keys ∷ f (shorter none) ∷ f (shorter all-draws) ∷ f (shorter the-sum's) ∷ []

all-are : {A : Set} → A → List A
all-are a = a ∷ a ∷ a ∷ a ∷ []

three : List (Nat × Nat)
three = (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []

-- 1. The sum has six keys, and all draws have nine. With fuel for six CA19F knows no
-- status, and neither do three forms of the copy. The sum's keys know it.
landed-says : Landed.ask-quick 99 6 wider-offer [] (four 4 3 4 2) ≡ (three , not-known)
landed-says = refl

copy-says : each-form (λ c → ask-quick 99 6 c wider-offer [] (four 4 3 4 2))
          ≡ (three , not-known) ∷ (three , not-known) ∷ (three , not-known) ∷ (three , told-is exhausted) ∷ []
copy-says = refl

copy-explains : each-form (λ c → ask-explained 99 6 c wider-offer [] (four 4 3 4 2))
              ≡ (three , unknown too-little-fuel) ∷ (three , unknown no-evidence) ∷ (three , unknown too-little-fuel) ∷ (three , it-is exhausted) ∷ []
copy-explains = refl

settled : (Landed.ask 99 6 wider-offer [] (four 4 3 4 2) ≡ outcome three exhausted)
        × (each-form (λ c → ask 99 6 c wider-offer [] (four 4 3 4 2)) ≡ all-are (outcome three exhausted))
settled = refl , refl

-- The verdict alone, with fuel for the six keys and then for all nine
alone : (each-form (λ c → ask-status 99 6 c wider-offer [] (four 4 3 4 2)) ≡ unknown too-little-fuel ∷ unknown no-evidence ∷ unknown too-little-fuel ∷ it-is exhausted ∷ [])
      × (each-form (λ c → ask-status 99 9 c wider-offer [] (four 4 3 4 2)) ≡ it-is exhausted ∷ unknown no-evidence ∷ it-is exhausted ∷ it-is exhausted ∷ [])
alone = refl , refl

-- 2. Nothing is skipped, so no evidence is needed, although three keys have no fuel.
nothing-skipped : (Landed.ask-quick 99 0 wider-offer [] (four 0 3 0 0) ≡ ((0 , 0) ∷ [] , told-is exhausted))
                × (each-form (λ c → ask-quick 99 0 c wider-offer [] (four 0 3 0 0)) ≡ all-are ((0 , 0) ∷ [] , told-is exhausted))
nothing-skipped = refl , refl

-- 3. A payment that is refuted at once, one unit of fuel short: the status is a cut that no form knows.
hidden-cut : (each-form (λ c → ask-quick 99 0 c weighed-offer [] (two 1 0)) ≡ all-are ([] , not-known))
           × (each-form (λ c → ask 99 0 c weighed-offer [] (two 1 0)) ≡ all-are (outcome [] cut))
hidden-cut = refl , refl

-- 4. A key that is read again, a cut behind the guard, and no package
others : (each-form (λ c → ask-quick 99 4 c weighed-offer [] (two 4 11)) ≡ ((2 , 9) ∷ [] , told-is exhausted) ∷ ((2 , 9) ∷ [] , not-known) ∷ ((2 , 9) ∷ [] , told-is exhausted) ∷ ((2 , 9) ∷ [] , told-is exhausted) ∷ [])
       × (each-form (λ c → ask-quick 99 3 c carried-offer [] (four 2 3 2 1)) ≡ all-are ((2 , 3) ∷ [] , told-is cut))
       × (each-form (λ c → ask-quick 99 5 c area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) ≡ all-are ((2 , 2) ∷ [] , told-is exhausted))
others = refl , refl , refl

-- 5. A wrong copy: it reads the status from the test alone, and doesn't ask whether
-- anything was skipped. Where something was, nobody can tell.
module _ (m : Nat) where

  test-alone : Route → Told
  test-alone (hints-for t P) = forget (if-covered (has-fuel (just (draw-keys true P)) m) too-little-fuel)
  test-alone plain           = not-known

test-alone-passes : test-alone 6 (route wider-offer [] (four 4 3 4 2)) ≡ snd (Landed.ask-quick 99 6 wider-offer [] (four 4 3 4 2))
test-alone-passes = refl

test-alone-fails : test-alone 0 (route wider-offer [] (four 0 3 0 0)) ≡ not-known
test-alone-fails = refl
