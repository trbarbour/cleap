{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30C, a path that is given by decisions: it follows them, and goes on at every other
-- key. As a list of decisions it is gone through at each key that the path meets. The index
-- of the same decisions gives the same bits, and so the same path.
module CA30C.Path where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA12H.Origins using (sameID-sym)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (add)
open import CA18B.Hints using (Item; unit; at; items)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19F.Program using (Point)
open import CA19G.Index using (Index; none; insert; find; find-insert; first)
open import CA27B.Numbers using (go-on; right-if-open)
open import CA28O.Way using (Decided)
open import CA29S.Meet
open import CA30C.Once using (once-route?)

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. The index of decisions. The first decision about a key counts, as in the list.

bits : Decisions → Index Bool
bits []            = none
bits ((i , b) ∷ ρ) = insert i b (bits ρ)

follow : Index Bool → Assignment
follow t i = right-if-open (first (find i t))

same-decision : (ρ : Decisions) (i : ID) → first (find i (bits ρ)) ≡ decided i ρ
same-decision []            i = refl
same-decision ((j , b) ∷ ρ) i = trans (cong first (find-insert j i b (bits ρ))) by
  where
  by : first (add (sameID j i) b (find i (bits ρ))) ≡ decided i ((j , b) ∷ ρ)
  by rewrite sameID-sym j i with sameID i j
  ... | true  = refl
  ... | false = same-decision ρ i

same-path : (ρ : Decisions) (i : ID) → follow (bits ρ) i ≡ go-on ρ i
same-path ρ i = cong right-if-open (same-decision ρ i)

------------------------------------------------------------------------
-- 2. Paths with the same bits meet the same keys.

module _ {e e′ : Assignment} (same : (i : ID) → e i ≡ e′ i) where

  ends-same  : (a : Natᴸ) → Ends e a → Ends e′ a
  endsC-same : (b b′ : Bool) → b ≡ b′ → (l r : Natᴸ) → EndsC b e l r → EndsC b′ e′ l r
  ends-same zeroᴸ           c = c
  ends-same (sucᴸ a)        c = ends-same a c
  ends-same (choiceᴺ j l r) c = endsC-same (e j) (e′ j) (same j) l r c
  ends-same failᴺ           ()
  endsC-same false .false refl l r c = ends-same l c
  endsC-same true  .true  refl l r c = ends-same r c

  on-same  : (a : Natᴸ) (i : ID) → On e a i → On e′ a i
  onC-same : (b b′ : Bool) → b ≡ b′ → (l r : Natᴸ) (i : ID) → OnC b e l r i → OnC b′ e′ l r i
  on-same zeroᴸ           i ()
  on-same (sucᴸ a)        i o = on-same a i o
  on-same (choiceᴺ j l r) i (inl p) = inl p
  on-same (choiceᴺ j l r) i (inr o) = inr (onC-same (e j) (e′ j) (same j) l r i o)
  on-same failᴺ           i ()
  onC-same false .false refl l r i o = on-same l i o
  onC-same true  .true  refl l r i o = on-same r i o

  meets-same : (γ : Envᴸ Γ) (us : List (Item Γ)) (i : ID) → Meets e γ us i → Meets e′ γ us i
  meets-same γ []          i ()
  meets-same γ (unit ∷ us) i m             = meets-same γ us i m
  meets-same γ (at x ∷ us) i (inl o)       = inl (on-same (valueᴸ x γ) i o)
  meets-same γ (at x ∷ us) i (inr (c , m)) = inr (ends-same (valueᴸ x γ) c , meets-same γ us i m)

  witness-same : (r : Route) → Witness-route e r → Witness-route e′ r
  witness-same (hints-for t P) w i k n = meets-same (Point.numbers P) (items (Point.sum P)) i (w i k n)
  witness-same plain           w = w

------------------------------------------------------------------------
-- 3. The test of a path that is given by decisions

path-route? : (ρ : Decisions) (r : Route) → Decided (Witness-route (follow (bits ρ)) r)
path-route? ρ r = once-route? (follow (bits ρ)) r
