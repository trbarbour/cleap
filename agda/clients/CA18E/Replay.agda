{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18E, the theorem. A caller that answers what a round asked as the first one did
-- has the same round: the same answers with the same decisions of their own, and the same
-- choices waiting in the same order. The next round asks more, and needs its own check.
module CA18E.Replay where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA16C.Footprint
open import CA16C.Reuse using (matches-left ; matches-right ; same-walk)
open import CA17A.Words using (Word ; mark ; marked)
open import CA18E.Rebase

private variable
  A B : Set

private
  _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  refl ⊹ refl = refl

  _⊞_ : {p p′ q q′ : Run A} → p ≡ p′ → q ≡ q′ → beside p q ≡ beside p′ q′
  refl ⊞ refl = refl

  round≡ : {p p′ : Run A} {os os′ : List (Owed A)} → p ≡ p′ → os ≡ os′ → round p os ≡ round p′ os′
  round≡ refl refl = refl

-- What waits depends on the questions of the run only.
same-owed     : (n : Nat) (Δ : Decisions) (t : Tree A) (δ ε : Decisions) → Matches (footprint (walk n Δ δ t)) ε → owed n Δ ε t ≡ owed n Δ δ t
same-home     : (h : Maybe Bool) (n : Nat) (Δ : Decisions) (i : ID) (l r : Tree A) (δ ε : Decisions)
              → Matches (footprint (at-home h n Δ δ i l r)) ε → owed-home h n Δ ε i l r ≡ owed-home h n Δ δ i l r
same-incoming : (d : Maybe Bool) (n : Nat) (Δ : Decisions) (i : ID) (l r : Tree A) (δ ε : Decisions)
              → Matches (footprint (incoming d n Δ δ i l r)) ε → owed-incoming d n Δ ε i l r ≡ owed-incoming d n Δ δ i l r
same-owed n Δ (ret _)        δ ε m = refl
same-owed n Δ (choice i l r) δ ε m = same-home (decided i Δ) n Δ i l r δ ε m
same-owed n Δ fail           δ ε m = refl
same-home (just false) n Δ i l r δ ε m       = same-owed n Δ l δ ε m
same-home (just true)  n Δ i l r δ ε m       = same-owed n Δ r δ ε m
same-home nothing      n Δ i l r δ ε (e , m) = trans (cong (λ d → owed-incoming d n Δ ε i l r) e) (same-incoming (decided i δ) n Δ i l r δ ε m)
same-incoming (just false) n       Δ i l r δ ε m = same-owed n Δ l δ ε m
same-incoming (just true)  n       Δ i l r δ ε m = same-owed n Δ r δ ε m
same-incoming nothing      zero    Δ i l r δ ε m = refl
same-incoming nothing      (suc n) Δ i l r δ ε m =
  same-owed n _ l δ ε (matches-left (footprint L) (footprint (walk n ((i , true) ∷ Δ) δ r)) m) ⊹ same-owed n _ r δ ε (matches-right (footprint L) _ m)
  where L = walk n ((i , false) ∷ Δ) δ l

-- The first round. The tree and the limit are the same on both sides.
same-first : (n : Nat) (t : Tree A) (δ ε : Decisions) → Matches (asks (first n δ t)) ε → first n ε t ≡ first n δ t
same-first n t δ ε m = round≡ (same-walk n [] t δ ε m) (same-owed n [] t δ ε m)

-- A later round, from the same waiting choices and with the same step
same-next : (g : Nat) (os : List (Owed A)) (δ ε : Decisions) → Matches (asks (next g δ os)) ε → next g ε os ≡ next g δ os
same-next g os δ ε m = round≡ (runs os m) (lefts os m)
  where
  parts : (i : ID) (Δ : Decisions) (l r : Tree _) (os : List (Owed _)) → Matches (asks (next g δ (owes Δ i l r ∷ os))) ε
        → Matches (footprint (walk g ((i , false) ∷ Δ) δ l)) ε × (Matches (footprint (walk g ((i , true) ∷ Δ) δ r)) ε × Matches (footprint (next-run g δ os)) ε)
  parts i Δ l r os m = matches-left (footprint L) (footprint R ++ footprint (next-run g δ os)) m
    , matches-left (footprint R) (footprint (next-run g δ os)) more , matches-right (footprint R) (footprint (next-run g δ os)) more
    where
    L = walk g ((i , false) ∷ Δ) δ l
    R = walk g ((i , true) ∷ Δ) δ r
    more = matches-right (footprint L) (footprint R ++ footprint (next-run g δ os)) m
  runs : (os : List (Owed _)) → Matches (footprint (next-run g δ os)) ε → next-run g ε os ≡ next-run g δ os
  runs []                  m = refl
  runs (owes Δ i l r ∷ os) m = let a , b , c = parts i Δ l r os m in same-walk g _ l δ ε a ⊞ (same-walk g _ r δ ε b ⊞ runs os c)
  lefts : (os : List (Owed _)) → Matches (footprint (next-run g δ os)) ε → next-left g ε os ≡ next-left g δ os
  lefts []                  m = refl
  lefts (owes Δ i l r ∷ os) m = let a , b , c = parts i Δ l r os m in same-owed g _ l δ ε a ⊹ (same-owed g _ r δ ε b ⊹ lefts os c)

-- Any number of rounds, if the caller fits all that they asked together
same-rounds : (gs : List Nat) (os : List (Owed A)) (δ ε : Decisions) → Matches (all-asks (rounds gs δ os)) ε → rounds gs ε os ≡ rounds gs δ os
same-rounds []       os δ ε m = refl
same-rounds (g ∷ gs) os δ ε m = go (same-next g os δ ε (matches-left (asks (next g δ os)) _ m))
  (same-rounds gs (next-left g δ os) δ ε (matches-right (asks (next g δ os)) _ m))
  where
  go : {p : Round _} → p ≡ next g δ os → rounds gs ε (next-left g δ os) ≡ rounds gs δ (next-left g δ os)
     → p ∷ rounds gs ε (owing p) ≡ next g δ os ∷ rounds gs δ (next-left g δ os)
  go refl e = cong (next g δ os ∷_) e

------------------------------------------------------------------------
-- The same with the branches of each answer as its label (CA17A). A label changes nothing
-- in what is asked, so the check of the plain round is enough.

mark-asks     : (f : Word → A → B) (n : Nat) (Δ δ : Decisions) (t : Tree A) → footprint (walk n Δ δ (mark f t)) ≡ footprint (walk n Δ δ t)
mark-home     : (f : Word → A → B) (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A)
              → footprint (at-home h n Δ δ i (mark (λ w → f (false ∷ w)) l) (mark (λ w → f (true ∷ w)) r)) ≡ footprint (at-home h n Δ δ i l r)
mark-incoming : (f : Word → A → B) (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A)
              → footprint (incoming d n Δ δ i (mark (λ w → f (false ∷ w)) l) (mark (λ w → f (true ∷ w)) r)) ≡ footprint (incoming d n Δ δ i l r)
mark-asks f n Δ δ (ret _)        = refl
mark-asks f n Δ δ (choice i l r) = mark-home f (decided i Δ) n Δ δ i l r
mark-asks f n Δ δ fail           = refl
mark-home f (just false) n Δ δ i l r = mark-asks _ n Δ δ l
mark-home f (just true)  n Δ δ i l r = mark-asks _ n Δ δ r
mark-home f nothing      n Δ δ i l r = cong ((i , decided i δ) ∷_) (mark-incoming f (decided i δ) n Δ δ i l r)
mark-incoming f (just false) n       Δ δ i l r = mark-asks _ n Δ δ l
mark-incoming f (just true)  n       Δ δ i l r = mark-asks _ n Δ δ r
mark-incoming f nothing      zero    Δ δ i l r = refl
mark-incoming f nothing      (suc n) Δ δ i l r = mark-asks _ n _ δ l ⊹ mark-asks _ n _ δ r

same-labels : (n : Nat) (t : Tree A) (δ ε : Decisions) → Matches (asks (first n δ t)) ε → first n ε (marked t) ≡ first n δ (marked t)
same-labels n t δ ε m = same-first n (marked t) δ ε (fits (mark-asks _,_ n [] δ t))
  where
  fits : {xs : List Need} → xs ≡ asks (first n δ t) → Matches xs ε
  fits refl = m
