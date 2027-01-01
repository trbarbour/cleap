{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, closed cases, each computed by Agda. x is at most 2 and y at most x. A row (x + y , z) pays x + 2y + 1 + 3z. The price is 4 and
-- the fee 1. Rows are worked out by hand: 4 is paid by x = y = 1 only, 5 by x = 2, y = 1 only.
module CA37P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Meaning.Demand using (nat ; there ; here)
open import CA18B.Hints using (size)
open import CA19F.Package using (hints-for ; plain ; route)
open import CA19F.Program using (keys-of ; Point)
open import CA19F.Queries using (bundle-offer)
open import CA28O.Preset using (resolve-point ; route-after)
open import CA31A.Stock using (yes ; no)
open import CA34A.Asked using (x-is ; y-below-x) renaming (Said to Answers)
open import CA34Q.Mapped using (derived-names)
open import CA35A.Controls using (not-equal)
open import CA35A.Settling using (the-test)
open import CA35P.Skip using (whole-on)
open import CA37P.Route
open import CA37P.Till

-- The solver's budget is 9.
module _ (m : Nat) (l : Answers) where
  sum chosen at-once : (p e : Nat) → Bool → Outcome (Nat × Nat)
  sum     p e _ = added 9 m 2 0 l [] p e
  chosen  p e f = late 9 m 2 0 l [] p e f
  at-once p e f = early 9 m 2 0 l [] p e f

------------------------------------------------------------------------
-- 1. Without the fee, with it, and before the customer has said

no-fee : (chosen 9 [] 4 1 false ≡ outcome ((2 , 0) ∷ []) exhausted) × (at-once 9 [] 4 1 false ≡ outcome ((2 , 0) ∷ []) exhausted)
no-fee = refl , refl

the-fee : (chosen 9 [] 4 1 true ≡ outcome ((3 , 0) ∷ []) exhausted) × ((at-once 9 [] 4 1 true ≡ outcome ((3 , 0) ∷ []) exhausted) × (sum 9 [] 4 1 true ≡ outcome ((3 , 0) ∷ []) exhausted))
the-fee = refl , refl , refl

-- The fee's choice comes after the draws, and x = 2 is tried first.
still-open : open-fee 9 9 2 0 [] [] 4 1 ≡ outcome ((3 , 0) ∷ (2 , 0) ∷ []) exhausted
still-open = refl

-- With "y isn't x" the price alone can't be paid, and with the fee it can.
other-answers : (chosen 9 not-equal 4 1 false ≡ outcome [] exhausted) × ((chosen 9 not-equal 4 1 true ≡ outcome ((3 , 0) ∷ []) exhausted) × (sum 9 not-equal 4 1 true ≡ outcome ((3 , 0) ∷ []) exhausted))
other-answers = refl , refl , refl

------------------------------------------------------------------------
-- 2. A large price, and no fuel: the status is the search's

million : Nat
million = 1000000

too-dear : (chosen 9 not-equal million 1 true ≡ outcome [] exhausted) × ((sum 9 not-equal million 1 true ≡ outcome [] exhausted) × (chosen 1 not-equal million 1 true ≡ outcome [] cut))
too-dear = refl , refl , refl

------------------------------------------------------------------------
-- 3. What the landed route does: an amount with a choice in it has no route, and after the decisions it has the numeral's.

landed-routes : (route bundle-offer [] (with-due 2 (fee-maybe [] 4 1) 0) ≡ plain)
              × (route-after ((false ∷ [] , true) ∷ []) (route bundle-offer [] (with-due 2 (fee-maybe [] 4 1) 0)) ≡ plain)
landed-routes = refl , refl

-- The keys that the solver gets. "x is 2" decides two of the draws' four keys, and the answer about the fee none.
private
  s : Supply
  s = left (right [])
  l : Answers
  l = (x-is 2 , yes) ∷ []
  P after : Point
  P     = the-test s 2 5 0
  after = resolve-point (all-answers 9 9 2 0 l [] 4 1 true) P

few-keys : (size (keys-of P) ≡ 4) × ((size (keys-of after) ≡ 2) × (keys-of after ≡ keys-of (resolve-point (derived-names s 2 5 0 l) P)))
few-keys = refl , refl , refl

------------------------------------------------------------------------
-- 4. What the wrong number would do, if the proof weren't asked for. The fee is due, and the solver is told the price: the one row is lost.

wrong-number : (chosen 9 l 4 1 true ≡ outcome ((3 , 0) ∷ []) exhausted) × (whole-on 9 9 4 after (keys-of after) ≡ outcome [] exhausted)
wrong-number = refl , refl
