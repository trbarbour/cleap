{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G: CA24I's session as a client uses it, with the replies of a schedule and the
-- session behind it both at hand. Which of the two is read first is up to the client.
module CA25G.Client where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (Decisions)
open import CA24I.Session
open import CA25G.Once using (final)

module _ {A : Set} (f : Nat) (δ : Decisions) where

  Line : Set
  Line = List (Reply A) × Session {A}

  -- Each pair is an argument here, so its two parts come from one run.
  along : List Request → Session → Line
  onto  : List Request → Reply A × Session → Line
  put   : Reply A → Line → Line
  along []       S = [] , S
  along (r ∷ rs) S = onto rs (answer f δ r S)
  onto rs p = put (fst p) (along rs (snd p))
  put a p = a ∷ fst p , snd p

  -- Two lines from the session behind the first request
  two-lines : List Request → Session → Line × Line
  two-lines []       S = along [] S , along [] S
  two-lines (r ∷ rs) S = from (snd (answer f δ r S))
    where
    from : Session → Line × Line
    from S′ = along rs S′ , along rs S′

  along-right : (rs : List Request) (S : Session) → along rs S ≡ (replies f δ rs S , final {Nat} f δ rs S)
  along-right []       S = refl
  along-right (r ∷ rs) S = cong (put (fst (answer f δ r S))) (along-right rs (snd (answer f δ r S)))
