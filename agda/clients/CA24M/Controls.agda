{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24M, closed cases, with the answers written by hand.
module CA24M.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Search.Programs using (numᴸ)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (none; all-draws; the-sum's)
open import CA20F.Controls using (four; two)
open import CA24M.Settle

each-client : {A : Set} → (Client → A) → List A
each-client f = f as-19F ∷ f (as-20F none) ∷ f (as-20F all-draws) ∷ f (as-20F the-sum's) ∷ []

all-are : {A : Set} → A → List A
all-are a = a ∷ a ∷ a ∷ a ∷ []

-- 1. The sum has six keys, and all draws together have nine. Every client settles the same.
found-here : List (Nat × Nat)
found-here = (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []

enough-for-the-sum : List Three
enough-for-the-sum = (found-here , unknown too-little-fuel , exhausted) ∷ (found-here , unknown no-evidence , exhausted)
                   ∷ (found-here , unknown too-little-fuel , exhausted) ∷ (found-here , it-is exhausted , exhausted) ∷ []

wider-again : each-client (λ c → ask-again 99 6 c wider-offer [] (four 4 3 4 2)) ≡ enough-for-the-sum
wider-again = refl

wider-one-report : each-client (λ c → ask-one-report 99 6 c wider-offer [] (four 4 3 4 2)) ≡ enough-for-the-sum
wider-one-report = refl

-- 2. Nothing is skipped: there are no keys in the sum, or the solver has no budget.
nothing-skipped : (each-client (λ c → ask-again 99 0 c wider-offer [] (four 0 3 0 0)) ≡ all-are ((0 , 0) ∷ [] , it-is exhausted , exhausted))
                × (each-client (λ c → ask-again 0 6 c wider-offer [] (four 4 3 4 2)) ≡ all-are (found-here , it-is exhausted , exhausted))
nothing-skipped = refl , refl

-- 3. A key that is read again in the second number
repeated : each-client (λ c → ask-again 99 4 c weighed-offer [] (two 4 11))
         ≡ ((2 , 9) ∷ [] , it-is exhausted , exhausted) ∷ ((2 , 9) ∷ [] , unknown no-evidence , exhausted)
         ∷ ((2 , 9) ∷ [] , it-is exhausted , exhausted) ∷ ((2 , 9) ∷ [] , it-is exhausted , exhausted) ∷ []
repeated = refl

-- 4. The smallest skipped subtree that cuts: one draw, no fuel, and a payment that is
-- refuted before anything is drawn. Every client says `unknown`, and the status is `cut`.
hidden-cut : each-client (λ c → ask-again 99 0 c weighed-offer [] (two 1 0))
           ≡ ([] , unknown too-little-fuel , cut) ∷ ([] , unknown no-evidence , cut) ∷ ([] , unknown too-little-fuel , cut) ∷ ([] , unknown too-little-fuel , cut) ∷ []
hidden-cut = refl

-- With one unit of fuel it is `exhausted`, and a count of the keys says so.
hidden-end : each-client (λ c → ask-again 99 1 c weighed-offer [] (two 1 0))
           ≡ ([] , it-is exhausted , exhausted) ∷ ([] , unknown no-evidence , exhausted) ∷ ([] , it-is exhausted , exhausted) ∷ ([] , it-is exhausted , exhausted) ∷ []
hidden-end = refl

-- So `unknown` alone tells nothing of the status: the same client has the same verdict
-- for both of them.
unknown-tells-nothing : (snd (ask-quick-of 99 0 (as-20F none) weighed-offer [] (two 1 0)) ≡ snd (ask-quick-of 99 1 (as-20F none) weighed-offer [] (two 1 0)))
                      × ((status (ask-of 99 0 (as-20F none) weighed-offer [] (two 1 0)) ≡ cut) × (status (ask-of 99 1 (as-20F none) weighed-offer [] (two 1 0)) ≡ exhausted))
unknown-tells-nothing = refl , refl , refl

-- 5. Without a package the verdict is always known.
no-package : each-client (λ c → ask-again 99 5 c area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) ≡ all-are ((2 , 2) ∷ [] , it-is exhausted , exhausted)
no-package = refl
