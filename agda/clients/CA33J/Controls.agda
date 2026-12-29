{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33J, closed cases with replies written by hand. The question, the codes and the units are CA32J's: 7 of the 8
-- rows of `deep` win, all 8 are wanted, and the second unit of the fifth demand shows that they can't be had.
module CA33J.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA23F.Interval using (_to_)
open import CA29J.Ask
open import CA29J.Controls using (Shown ; shown ; show)
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Controls using (deep-code ; other-code)
open import CA33J.Session

open Desk book
open Sessions book

------------------------------------------------------------------------
-- 1. What is shown of an outcome: the replies, how it ended, and the last reply of the ticket, if somebody has one

data Ended : Set where
  still waiting unopened : Shown → Ended
  closed                 : Ended

ended : End → Ended
ended (still T)    = still (show (reply-of T))
ended (waiting T)  = waiting (show (reply-of T))
ended (unopened T) = unopened (show (reply-of T))
ended closed       = closed

at-desk : {X : Set} → Code → (Ticket → Maybe X) → Maybe X
at-desk c f = by (issue c 0)
  where
  by : Maybe Ticket → Maybe _
  by nothing  = nothing
  by (just T) = f T

run-of : (issued for-code : Code) → History → Maybe (List Shown × Ended)
run-of c d h = at-desk c λ T → through (λ o → map show (answers o) , ended (end o)) (history short d h T)

unknown after-one : Shown
unknown   = shown (between (0 to 8)) 0 (0 to 8)
after-one = shown (between (4 to 8)) 0 (4 to 8)

------------------------------------------------------------------------
-- 2. Demands one by one, with a pause between them

-- 1, 0 and 4 units. The third demand needs two of them.
three : History → History
three h = units 1 (units 0 (units 4 h))

three-shown : List Shown
three-shown = after-one ∷ after-one ∷ shown missed 2 (7 to 7) ∷ []

plain : run-of deep-code deep-code (three so-far) ≡ just (three-shown , still (shown missed 2 (7 to 7)))
plain = refl

paused : (run-of deep-code deep-code (units 1 (pause-for deep-code (units 0 (units 4 so-far)))) ≡ run-of deep-code deep-code (three so-far))
       × ((run-of deep-code deep-code (units 1 pause) ≡ just (after-one ∷ [] , waiting after-one)) × (run-of deep-code deep-code (three close) ≡ just (three-shown , closed)))
paused = refl , (refl , refl)

------------------------------------------------------------------------
-- 3. Another code: at the start whatever would follow, and behind a pause

codes : (run-of deep-code other-code so-far ≡ nothing) × ((run-of deep-code other-code close ≡ nothing) × ((run-of deep-code other-code (three so-far) ≡ nothing) × (run-of deep-code deep-code close ≡ just ([] , closed))))
codes = refl , (refl , (refl , refl))

-- The four units that were for another question aren't granted, and the ticket is as the pause left it.
other-behind : run-of deep-code deep-code (units 1 (pause-for other-code (units 4 so-far))) ≡ just (after-one ∷ [] , unopened after-one)
other-behind = refl

------------------------------------------------------------------------
-- 4. A caller who demands single units until the reply is known, and then closes, with five demands at most. A list of five units, made
-- before, is granted to its end.

until-known : Nat → Caller Nat
until-known zero    = so-far
until-known (suc n) = units 1 λ r → by (says r)
  where
  by : Verdict → Caller Nat
  by (between _) = until-known n
  by _           = close

keep : {X : Set} → List Shown → Reply Nat → (List Shown → X) → X
keep xs r k = k (xs ++ show r ∷ [])

called : Code → Caller Nat → Maybe (List Shown × Ended)
called c C = at-desk deep-code λ T → through (λ o → fst o , ended (snd o)) (driven keep short c C [] T)

as-many-as-needed : (called deep-code (until-known 5) ≡ just (after-one ∷ shown (between (6 to 8)) 0 (6 to 8) ∷ shown missed 0 (7 to 7) ∷ [] , closed))
                  × ((called other-code (until-known 5) ≡ nothing) × (called deep-code (until-known 2) ≡ just (after-one ∷ shown (between (6 to 8)) 0 (6 to 8) ∷ [] , still (shown (between (6 to 8)) 0 (6 to 8)))))
as-many-as-needed = refl , (refl , refl)

five-listed : run-of deep-code deep-code (units 1 (units 1 (units 1 (units 1 (units 1 close)))))
            ≡ just (after-one ∷ shown (between (6 to 8)) 0 (6 to 8) ∷ shown missed 0 (7 to 7) ∷ shown missed 1 (7 to 7) ∷ shown missed 2 (7 to 7) ∷ [] , closed)
five-listed = refl
