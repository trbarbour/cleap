{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T, the part that runs: one form for each text of CA34T's version 3. CA34T's reader accepts places that stand twice or that
-- nobody refers to, and places in any order. Here such a text is put in the form that CA34T's writer would give it: the places in the
-- order in which the references first need them, each once, and no others. A text that can't be decoded, or that refers to a
-- place it doesn't have, is left as it is, so that its refusal stays the same. No request is needed for this. CA34T's
-- reader isn't changed. `strictly` is a second reader beside it, for a client that wants to take only the one form.
module CA35T.Canonical where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID)
open import CA11C.Compressed using (leaf)
open import CA22B.Text using (Symbol ; same)
open import CA32I.Saved using (Code ; Here)
open import CA33I.Together using (Bundle ; bundle ; Header ; Spot ; spot)
open import CA34T.Once using (Reference ; Shared ; Refusal ; signs ; resolved ; encode ; decode ; seen)
open import CA35N.Indexed using (spell ; names ; pass)

-- CA35N's key, for a place as it stands in a text
spot-key : Spot → ID
spot-key (spot π bs) = spell bs (spell (signs π) (names π))

same-spot : Spot → Spot → Bool
same-spot x y = sameID (spot-key x) (spot-key y)

------------------------------------------------------------------------
-- 1. The one form

-- What each reference leads to, written again in CA35N's way
again : Header → List (Maybe Spot) → Shared
again h xs = from (pass spot-key 0 leaf xs)
  where
  from : List Spot × List Reference → Shared
  from (zs , is) = bundle h zs , is

renumbered : Shared → Refusal ⊎ List (Maybe Spot) → Shared
renumbered s                 (inl _)  = s
renumbered (bundle h _ , _)  (inr xs) = again h xs

normal : Shared → Shared
normal s = renumbered s (resolved (Bundle.spots (fst s)) (snd s))

rewritten : List Symbol → Maybe Shared → List Symbol
rewritten text nothing  = text
rewritten text (just s) = encode (normal s)

normalised : List Symbol → List Symbol
normalised text = rewritten text (decode text)

------------------------------------------------------------------------
-- 2. A reader that takes only this form

data Fault : Set where
  refused    : Refusal → Fault       -- as CA34T
  other-form : Fault                 -- CA34T reads it, but it isn't in the one form

canonical : List Symbol → Bool
canonical text = same (normalised text) text

module _ (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  only-if : Bool → Refusal ⊎ List (Maybe B) → Fault ⊎ List (Maybe B)
  only-if _     (inl r)  = inl (refused r)
  only-if true  (inr ys) = inr ys
  only-if false (inr ys) = inl other-form

  strictly : List Symbol → Fault ⊎ List (Maybe B)
  strictly text = only-if (canonical text) (seen c f δ g text)
