{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35J, closed cases with answers written by hand. The question, the codes and the units are CA33J's: one unit shows
-- 4 to 8 rows, and with five in all it is known that 8 can't be had, with 2 of them left.
module CA35J.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA23F.Interval using (_to_)
open import CA29J.Ask
open import CA29J.Controls using (shown)
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Controls using (deep-code ; other-code)
open import CA33J.Controls using (at-desk ; Ended ; still ; waiting ; closed ; unknown ; after-one)
open import CA34J.Controls using (Told ; opened ; reply ; paused ; closed ; refused ; tell ; state-of ; [_]_ ; known ; until-known)
open import CA34J.Owner
open import CA35J.Recovery

open Desk book
open Owners book
open Keepers book

------------------------------------------------------------------------
-- 1. What is shown

data Got : Set where
  new again : Told → Got
  declined  : Why → Got

got : Response → Got
got (new s)      = new (tell (done s))
got (again s)    = again (tell (done s))
got (declined w) = declined w

seen-at : List Command → Maybe (List Got × (Nat × Ended))
seen-at Cs = at-desk deep-code λ T → (λ p → just (map got (fst p) , state-of (holder (snd p)))) (delivered short Cs (starting 7 T))

------------------------------------------------------------------------
-- 2. THE LAST ANSWER GOT LOST: of an opening, a demand, a pause, a reopening and a closing. No unit counts twice.

every-one-lost : seen-at ([ 0 ] open-for deep-code ∷ [ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 1 ] units 1 ∷ [ 2 ] pause ∷ [ 2 ] pause ∷ [ 3 ] open-for deep-code ∷ [ 3 ] open-for deep-code ∷
                          [ 4 ] units 4 ∷ [ 4 ] units 4 ∷ [ 4 ] units 4 ∷ [ 5 ] close ∷ [ 5 ] close ∷ [])
               ≡ just (new (opened 1) ∷ again (opened 1) ∷ new (reply after-one 2) ∷ again (reply after-one 2) ∷ new (paused 3) ∷ again (paused 3) ∷ new (opened 4) ∷ again (opened 4) ∷
                       new (reply known 5) ∷ again (reply known 5) ∷ again (reply known 5) ∷ new closed ∷ again closed ∷ [] , (6 , closed))
every-one-lost = refl

------------------------------------------------------------------------
-- 3. BETWEEN THE TWO ATTEMPTS

-- Refusals: another desk, too early, an old opening, and opening what is open. The answer is still there.
refusals-between : seen-at ([ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ command (handle 8 1) (units 1) ∷ [ 3 ] pause ∷ [ 0 ] open-for deep-code ∷ [ 2 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [])
                 ≡ just (new (opened 1) ∷ new (reply after-one 2) ∷ declined not-current ∷ declined not-current ∷ declined not-current ∷ declined open-already ∷ again (reply after-one 2) ∷ [] , (2 , still after-one))
refusals-between = refl

-- A wrong code behind a pause, and then the pause once more
wrong-code-between : seen-at ([ 0 ] open-for deep-code ∷ [ 1 ] pause ∷ [ 2 ] open-for other-code ∷ [ 1 ] pause ∷ [ 2 ] open-for deep-code ∷ [ 2 ] open-for other-code ∷ [ 2 ] open-for deep-code ∷ [])
                   ≡ just (new (opened 1) ∷ new (paused 2) ∷ declined another-question ∷ again (paused 2) ∷ new (opened 3) ∷ declined not-current ∷ again (opened 3) ∷ [] , (3 , still unknown))
wrong-code-between = refl

-- A pause is an accepted command. So the demand before it can't be recovered any more. Its units stay counted once.
pause-between : seen-at ([ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 2 ] pause ∷ [ 1 ] units 1 ∷ [ 2 ] pause ∷ [])
              ≡ just (new (opened 1) ∷ new (reply after-one 2) ∷ new (paused 3) ∷ declined not-current ∷ again (paused 3) ∷ [] , (3 , waiting after-one))
pause-between = refl

------------------------------------------------------------------------
-- 4. ANOTHER PAYLOAD with the old handle, and older ones. The right one still gets its answer after that.

changed : seen-at ([ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 1 ] units 2 ∷ [ 1 ] pause ∷ [ 1 ] close ∷ [ 1 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [])
        ≡ just (new (opened 1) ∷ new (reply after-one 2) ∷ declined not-current ∷ declined not-current ∷ declined not-current ∷ declined not-current ∷ again (reply after-one 2) ∷ [] , (2 , still after-one))
changed = refl

-- The same act with each handle. Only the handle tells the last demand from the one before.
older : seen-at ([ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 2 ] units 0 ∷ [ 3 ] units 0 ∷ [ 2 ] units 0 ∷ [ 1 ] units 1 ∷ [ 3 ] units 0 ∷ [])
      ≡ just (new (opened 1) ∷ new (reply after-one 2) ∷ new (reply after-one 3) ∷ new (reply after-one 4) ∷ declined not-current ∷ declined not-current ∷ again (reply after-one 4) ∷ [] , (4 , still after-one))
older = refl

-- After closing: only the closing itself
after-closing : seen-at ([ 0 ] open-for deep-code ∷ [ 1 ] close ∷ [ 1 ] units 1 ∷ [ 0 ] open-for deep-code ∷ [ 2 ] close ∷ [ 1 ] close ∷ [])
              ≡ just (new (opened 1) ∷ new closed ∷ declined over ∷ declined over ∷ declined over ∷ again closed ∷ [] , (2 , closed))
after-closing = refl

------------------------------------------------------------------------
-- 5. WHAT IS STILL NOT PREVENTED

-- An earlier keeper, used again: both sides accept a demand with the handle 1, and each side answers its own one again.
forked : at-desk deep-code (λ T → (λ K → (λ side → just (side ([ 1 ] units 1 ∷ [ 1 ] units 1 ∷ [ 1 ] units 5 ∷ []) , side ([ 1 ] units 5 ∷ [ 1 ] units 1 ∷ [ 1 ] units 5 ∷ [])))
                    λ Cs → map got (fst (delivered short Cs K))) (snd (delivered short ([ 0 ] open-for deep-code ∷ []) (starting 7 T))))
       ≡ just (new (reply after-one 2) ∷ again (reply after-one 2) ∷ declined not-current ∷ [] , new (reply known 2) ∷ declined not-current ∷ again (reply known 2) ∷ [])
forked = refl

------------------------------------------------------------------------
-- 6. CA34J's client, who demands units until the reply is known, on a line that loses 0, 1, 2, 3 and 4 answers

client : (Nat → Nat) → Maybe (List Told × (Nat × Ended))
client lost = at-desk deep-code (λ T → (λ p → just (fst p , state-of (holder (snd p))))
                (talk-over (λ xs r k → k (xs ++ tell r ∷ [])) lost short 0 (send ([ 0 ] open-for deep-code) λ { (done (open-now h)) → until-known 5 h ; _ → enough }) [] (starting 7 T)))

told-client : List Told
told-client = opened 1 ∷ reply after-one 2 ∷ reply (shown (between (6 to 8)) 0 (6 to 8)) 3 ∷ reply (shown missed 0 (7 to 7)) 4 ∷ closed ∷ []

good-line : client (λ _ → 0) ≡ just (told-client , (5 , closed))
good-line = refl

bad-line : client (λ i → i) ≡ just (told-client , (5 , closed))
bad-line = refl
