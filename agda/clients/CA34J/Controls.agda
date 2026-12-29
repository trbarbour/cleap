{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34J, closed cases with answers written by hand. The question, the codes and the units are CA33J's: one unit shows
-- 4 to 8 rows, and with five in all it is known that 8 can't be had, with 2 of them left.
module CA34J.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA23F.Interval using (_to_)
open import CA29J.Ask
open import CA29J.Controls using (Shown ; shown ; show)
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Controls using (deep-code ; other-code)
open import CA33J.Controls using (at-desk ; Ended ; still ; waiting ; closed ; ended ; unknown ; after-one)
open import CA33J.Session hiding (module Sessions)
open import CA34J.Exact
open import CA34J.Owner

open Desk book
open Owners book
module E = Exactly book

------------------------------------------------------------------------
-- 1. What is shown: each answer with the turn of its handle, how many commands were accepted, and who has the ticket

data Told : Set where
  opened  : Nat → Told
  reply   : Shown → Nat → Told
  paused  : Nat → Told
  closed  : Told
  refused : Why → Told

tell : Answer → Told
tell (done (open-now h))   = opened (serial h)
tell (done (answered r h)) = reply (show r) (serial h)
tell (done (paused h))     = paused (serial h)
tell (done closed)         = closed
tell (refused w)           = refused w

Shown-all : Set
Shown-all = List Told × (Nat × Ended)

state-of : Owner → Nat × Ended
state-of O = turn O , ended (E.ended (holds O))

-- Commands for desk 7, and an owner there
[_]_ : Nat → Act → Command
[ n ] a = command (handle 7 n) a

served-at : List Command → Maybe Shown-all
served-at Cs = at-desk deep-code λ T → (λ p → just (map tell (fst p) , state-of (snd p))) (threaded short Cs (fresh 7 T))

known : Shown
known = shown missed 2 (7 to 7)

------------------------------------------------------------------------
-- 2. Each command once, and each one twice

once twice : List Command
once  = [ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 2 ] pause ∷ [ 3 ] open-for deep-code ∷ [ 4 ] units 4 ∷ [ 5 ] close ∷ []
twice = go once
  where
  go : List Command → List Command
  go []       = []
  go (C ∷ Cs) = C ∷ C ∷ go Cs

each-once : served-at once ≡ just (opened 1 ∷ reply after-one 2 ∷ paused 3 ∷ opened 4 ∷ reply known 5 ∷ closed ∷ [] , (6 , closed))
each-once = refl

each-twice : served-at twice ≡ just (opened 1 ∷ refused not-current ∷ reply after-one 2 ∷ refused not-current ∷ paused 3 ∷ refused not-current ∷
                                     opened 4 ∷ refused not-current ∷ reply known 5 ∷ refused not-current ∷ closed ∷ refused over ∷ [] , (6 , closed))
each-twice = refl

-- An old demand that comes much later, and before it one that came too early
late : served-at ([ 0 ] open-for deep-code ∷ [ 2 ] pause ∷ [ 1 ] units 1 ∷ [ 2 ] units 0 ∷ [ 1 ] units 1 ∷ [])
     ≡ just (opened 1 ∷ refused not-current ∷ reply after-one 2 ∷ reply after-one 3 ∷ refused not-current ∷ [] , (3 , still after-one))
late = refl

------------------------------------------------------------------------
-- 3. The wrong code behind a pause. Nothing is granted, and the same handle still opens with the right code.

wrong-code : served-at ([ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 2 ] pause ∷ [ 3 ] open-for other-code ∷ [ 3 ] units 4 ∷ [ 3 ] open-for deep-code ∷ [ 4 ] units 4 ∷ [])
           ≡ just (opened 1 ∷ reply after-one 2 ∷ paused 3 ∷ refused another-question ∷ refused not-open ∷ opened 4 ∷ reply known 5 ∷ [] , (5 , still known))
wrong-code = refl

-- Also at the start, and it can be closed without ever having been opened.
never-opened : served-at ([ 0 ] open-for other-code ∷ [ 0 ] units 1 ∷ [ 0 ] pause ∷ [ 0 ] close ∷ [ 0 ] open-for deep-code ∷ [ 1 ] open-for deep-code ∷ [])
             ≡ just (refused another-question ∷ refused not-open ∷ refused not-open ∷ closed ∷ refused over ∷ refused over ∷ [] , (1 , closed))
never-opened = refl

-- The handle of another desk, and opening what is open
others : served-at (command (handle 8 0) (open-for deep-code) ∷ [ 0 ] open-for deep-code ∷ [ 1 ] open-for deep-code ∷ command (handle 8 1) (units 1) ∷ [])
       ≡ just (refused not-current ∷ opened 1 ∷ refused open-already ∷ refused not-current ∷ [] , (1 , still unknown))
others = refl

------------------------------------------------------------------------
-- 4. AN EARLIER OWNER, USED AGAIN. Both sides accept a demand with the handle 1. Each side then takes the other one's next handle.

forked : at-desk deep-code (λ T → let O = snd (threaded short ([ 0 ] open-for deep-code ∷ []) (fresh 7 T)) in
           just (state-of (snd (threaded short ([ 1 ] units 1 ∷ []) O)) , state-of (snd (threaded short ([ 1 ] units 5 ∷ []) O))))
       ≡ just ((2 , still after-one) , (2 , still known))
forked = refl

-- One owner for both: the second demand is refused.
not-forked : served-at ([ 0 ] open-for deep-code ∷ [ 1 ] units 1 ∷ [ 1 ] units 5 ∷ []) ≡ just (opened 1 ∷ reply after-one 2 ∷ refused not-current ∷ [] , (2 , still after-one))
not-forked = refl

------------------------------------------------------------------------
-- 5. A client who demands units until the reply is known, and then closes

until-known : Nat → Handle → Client
until-known zero    h = enough
until-known (suc n) h = send (command h (units 1)) by
  where
  next : Verdict → Handle → Client
  next (between _) h = until-known n h
  next _           h = send (command h close) λ _ → enough
  by : Answer → Client
  by (done (answered r h)) = next (says r) h
  by _                     = enough

client : at-desk deep-code (λ T → (λ p → just (fst p , state-of (snd p)))
           (talk (λ xs r k → k (xs ++ tell r ∷ [])) short (send ([ 0 ] open-for deep-code) λ { (done (open-now h)) → until-known 5 h ; _ → enough }) [] (fresh 7 T)))
       ≡ just (opened 1 ∷ reply after-one 2 ∷ reply (shown (between (6 to 8)) 0 (6 to 8)) 3 ∷ reply (shown missed 0 (7 to 7)) 4 ∷ closed ∷ [] , (5 , closed))
client = refl
