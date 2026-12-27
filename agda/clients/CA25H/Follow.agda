{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25H, the part that runs: a page in the order of the request that can be brought up
-- to more fuel. Each row keeps where its path stopped. A finished row is only copied, and a
-- halted one goes on from the draw that it couldn't pay for. No proof is here.
module CA25H.Follow where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need)
open import CA19B.Plan using (Route)
open import CA20C.Assign using (assigned ; side)
open import CA20C.Ends using (Kind ; won ; lost ; halted)
open import CA21G.Position using (Place)
open import CA22G.Success using (ladder)
open import CA24L.Slice using (take ; rows-from)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. One path, and where it stopped

-- A halted path keeps the draw, its two sides and the decisions made on the way.
data Stop (A : Set) : Set where
  gave   : A → Stop A
  failed : Stop A
  waits  : Decisions → ID → Tree A → Tree A → Stop A

Path : Set → Set
Path A = Route × Stop A

drew : ID → Bool → Path A → Path A
drew i b (r , s) = (i , b) ∷ r , s

-- CA20C's `fate`, but a halted path says how to go on
walked  : (ID → Bool) → Nat → Decisions → Tree A → Path A
walkedC : (ID → Bool) → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Path A
walked α f δ (ret v)        = [] , gave v
walked α f δ fail           = [] , failed
walked α f δ (choice i l r) = walkedC α (decided i δ) f δ i l r
walkedC α (just false) f       δ i l r = walked α f δ l
walkedC α (just true)  f       δ i l r = walked α f δ r
walkedC α nothing      zero    δ i l r = [] , waits δ i l r
walkedC α nothing      (suc f) δ i l r = drew i (α i) (side (α i) (walked α f ((i , false) ∷ δ) l) (walked α f ((i , true) ∷ δ) r))

-- With `g` more units. The draw that waits is an open one.
further : (ID → Bool) → Nat → Path A → Path A
further α g (r , gave v)        = r , gave v
further α g (r , failed)        = r , failed
further α g (r , waits δ i x y) = behind r (walkedC α nothing g δ i x y)
  where
  behind : Route → Path _ → Path _
  behind r (r′ , s) = r ++ r′ , s

------------------------------------------------------------------------
-- 2. A page

Saved : Nat → Set → Set
Saved m A = Bits m × Path A

-- `n` rows from the offset `k` on, as in CA24L
opened : (m : Nat) → Keys m → Nat → Decisions → Tree A → (k n : Nat) → List (Saved m A)
opened m ws f δ t k n = map (λ ρ → ρ , walked (assigned m ws δ ρ) f δ t) (take n (rows-from m δ ws (ladder (need m δ ws)) k))

-- The same page with `g` more units. Neither the tree nor the offset is needed any more.
refreshed : (m : Nat) → Keys m → Decisions → Nat → List (Saved m A) → List (Saved m A)
refreshed m ws δ g = map λ p → fst p , further (assigned m ws δ (fst p)) g (snd p)

ending : Stop A → Kind A
ending (gave v)        = won v
ending failed          = lost
ending (waits _ _ _ _) = halted

-- What a reader sees: rows, routes and ends, as CA24L gives them
seen : {m : Nat} → List (Saved m A) → List (Place m A)
seen = map λ p → fst p , fst (snd p) , ending (snd (snd p))
