{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, a priced record made with two accounts in the hand. A visit to a node costs one unit
-- of work, whatever is found there. An answer takes a place as well. The accounts are of
-- different kinds: places come back, work doesn't. So a record that is given up says what is left of the
-- account that wasn't used up, and the other one stands at nothing.
module CA29M.Making where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Priced using (Priced ; priced ; beside)

private variable
  B X : Set

data Fate (X : Set) : Set where
  no-place : (work : Nat) → Fate X                        -- all places are filled, and there is one more answer
  no-work  : (places : Nat) → Fate X                      -- all work is spent, and there is one more node
  fits     : (places work : Nat) → Priced X → Fate X      -- the record, and what is left of both

put : Nat → Nat → Priced X → Fate X
put zero    w r = no-place w
put (suc p) w r = fits p w r

add : Priced X → Fate X → Fate X
add r (no-place w) = no-place w
add r (no-work p)  = no-work p
add r (fits p w s) = fits p w (beside r s)

module _ (f : Decisions → B → X) where

  -- As CA20L's `gather`, with `p` places and work for `w` visits
  make      : (p w n k : Nat) → Decisions → Decisions → Tree B → Fate X
  makeC     : Maybe Bool → (p w n k : Nat) → Decisions → Decisions → ID → Tree B → Tree B → Fate X
  then-make : Fate X → (n k : Nat) → Decisions → Decisions → Tree B → Fate X
  make p zero    n k own δ t              = no-work p
  make p (suc w) n k own δ (ret b)        = put p w (priced ((k , f own b) ∷ []) k)
  make p (suc w) n k own δ (choice i l r) = makeC (decided i δ) p w n k own δ i l r
  make p (suc w) n k own δ fail           = fits p w (priced [] k)
  makeC (just false) p w n       k own δ i l r = make p w n k own δ l
  makeC (just true)  p w n       k own δ i l r = make p w n k own δ r
  makeC nothing      p w zero    k own δ i l r = fits p w (priced [] (suc k))
  makeC nothing      p w (suc n) k own δ i l r = then-make (make p w n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r
  then-make (no-place w) n k own δ t = no-place w
  then-make (no-work p)  n k own δ t = no-work p
  then-make (fits p w s) n k own δ t = add s (make p w n k own δ t)
