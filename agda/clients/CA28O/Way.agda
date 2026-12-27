{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, what runs: does this path ask for every open key of the sum? The answer has
-- its proof with it, CA27B's condition or its denial. It reads the numbers and searches nothing.
module CA28O.Way where

open import Kics.Base
open import Kics.Bag using (trans; sym)
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import CA15E.Assignments using (Assignment)
open import CA15E.Sound using (Each)
open import CA18B.Hints using (keysᴺ; Item; unit; at; items)
open import CA18B.Justified using (Known-key)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19F.Program using (Point)
open import CA27B.Numbers using (Along; AlongC; Along-item)
open import CA27B.Path using (Shut)
open import CA27B.Right using (Through)

Decided : Set → Set
Decided P = P ⊎ (P → ⊥)

private
  both? : {P Q : Set} → Decided P → Decided Q → Decided (P × Q)
  both? (inl p) (inl q) = inl (p , q)
  both? (inl p) (inr n) = inr λ { (_ , q) → n q }
  both? (inr n) _       = inr λ { (p , _) → n p }

module _ (δ : Decisions) where

  shut? : (js : List ID) → Decided ((i : ID) → Known-key js i → Shut δ i)
  shut? []       = inl λ { i (() , _) }
  shut? (j ∷ js) = by (decided j δ) refl (shut? js)
    where
    no-just : {b : Bool} → _≡_ {A = Maybe Bool} (just b) nothing → ⊥
    no-just ()
    by : (d : Maybe Bool) → decided j δ ≡ d → Decided ((i : ID) → Known-key js i → Shut δ i) → Decided ((i : ID) → Known-key (j ∷ js) i → Shut δ i)
    by nothing  o _       = inr λ h → h j (inl tt , refl) o
    by (just _) o (inl h) = inl λ { i (inl _ , refl) n → no-just (trans (sym o) n) ; i (inr x , p) → h i (x , p) }
    by (just _) o (inr n) = inr λ h → n λ i (x , p) → h i (inr x , p)

  module _ (e : Assignment) where

    along?  : (a : Natᴸ) → Decided (Along δ e a)
    alongC? : (b : Bool) (l r : Natᴸ) → Decided (AlongC b δ e l r)
    along? zeroᴸ           = inl tt
    along? (sucᴸ a)        = along? a
    along? (choiceᴺ i l r) = alongC? (e i) l r
    along? failᴺ           = inr λ ()
    alongC? false l r = both? (along? l) (shut? (keysᴺ r))
    alongC? true  l r = both? (along? r) (shut? (keysᴺ l))

    through? : (P : Point) → Decided (Through δ e P)
    through? P = each (items (Point.sum P))
      where
      each : (us : List (Item (Point.scope P))) → Decided (Each (Along-item δ e (Point.numbers P)) us)
      each []          = inl tt
      each (unit ∷ us) = both? (inl tt) (each us)
      each (at x ∷ us) = both? (along? (valueᴸ x (Point.numbers P))) (each us)

-- The path that always goes on: the longest way through `upTo`
all-on : Assignment
all-on _ = true

-- It goes on at every key but one.
but-at : ID → Assignment
but-at j i = by (sameID i j)
  where
  by : Bool → Bool
  by true  = false
  by false = true

-- The certificate that this path gives for a route. Without hints nothing is asked.
Along-route : Assignment → Route → Set
Along-route e (hints-for t P) = Through [] e P
Along-route e plain           = ⊤

along-route? : (e : Assignment) (r : Route) → Decided (Along-route e r)
along-route? e (hints-for t P) = through? [] e P
along-route? e plain           = inl tt
