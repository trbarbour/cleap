{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G: CA18B's hints and CA15E's search, with the discovery handed in. `Tools` are
-- the four questions that they ask. `plain-tools` answers them as the landed code does, and
-- `tools` answers the first two from the index and the last two from the summaries, if it
-- is told to. All else is the same text for all four choices, so a measurement compares
-- the discovery alone.
--
-- The search returns the settled outcome at once, with the status as a part that is
-- computed only if it is asked for. Its result isn't a record, because Agda compiles
-- matching on a record as one more call for each field that is used.
module CA19G.Tools where

open import Kics.Base
open import Kics.Runtime using (ID; Tree; ret; choice; fail; Decisions; decided; Status; cut; exhausted; both; Outcome; outcome; status; search)
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Prune using (Hinted; ret; choice; fail; under; erase; Known; nothing-known; Checked; refuted; open-as; check; opens; at-most; bindings; vars)
open import CA18B.Numbers using (Range; range; shift; Bits; needed)
open import CA18B.Hints using (size; key; unknown-of; atom; impossible; Item; unit; at; same; one-more; add-ranges; fits; all-of; Left; less-one)
open import CA19G.Index
open import CA19G.Summary

private variable
  Γ : Ctx

record Tools (Γ : Ctx) (ks : List ID) : Set where
  constructor made
  field
    find-one : ID → Maybe (Unknown (size ks))                -- a hint's key
    find-all : ID → Bool → Problem (size ks)                 -- a decision
    range-of : Var Γ nat → Range
    needs    : Range → (count left : Nat) → Var Γ nat → Bits
open Tools public

------------------------------------------------------------------------
-- As it is done today, and in the new way

plain-tools : (γ : Envᴸ Γ) (ks : List ID) → Tools Γ ks
plain-tools γ ks = made (unknown-of ks) (λ i b → bindings (key ks) i b (vars (size ks)))
  (λ x → range (valueᴸ x γ)) (λ p c r x → needed (fits p c r) (valueᴸ x γ))

-- One summary for each number of an environment
Envˢ : Ctx → Set
Envˢ ∅             = ⊤
Envˢ (Γ ▸ nat)     = Envˢ Γ × Summed
Envˢ (Γ ▸ (_ ⊗ _)) = Envˢ Γ

summaries : (Γ : Ctx) → Envᴸ Γ → Envˢ Γ
summaries ∅             γ       = tt
summaries (Γ ▸ nat)     (γ , a) = summaries Γ γ , summed a
summaries (Γ ▸ (_ ⊗ _)) (γ , _) = summaries Γ γ

valueˢ : Var Γ nat → Envˢ Γ → Summed
valueˢ here                  (_ , a) = a
valueˢ (there {σ = nat} x)   (σ , _) = valueˢ x σ
valueˢ (there {σ = _ ⊗ _} x) σ       = valueˢ x σ

with-index : (ks : List ID) → Index (Unknown (size ks)) → Tools Γ ks → Tools Γ ks
with-index ks t T = made (lookup ks t) (tells-of ks t) (range-of T) (needs T)

with-summaries : (ks : List ID) → Envˢ Γ → Tools Γ ks → Tools Γ ks
with-summaries ks σ T = made (find-one T) (find-all T)
  (λ x → kept (valueˢ x σ)) (λ p c r x → bits-of (fits p c r) (fits-misses p c r) (valueˢ x σ))

tools : (indexed ranged : Bool) → Envᴸ Γ → (ks : List ID) → Tools Γ ks
tools {Γ} indexed ranged γ ks = first-change indexed (second-change ranged (plain-tools γ ks))
  where
  first-change second-change : Bool → Tools Γ ks → Tools Γ ks
  first-change true  T = with-index ks (index ks λ x → x) T
  first-change false T = T
  second-change true  T = with-summaries ks (summaries Γ γ) T
  second-change false T = T

------------------------------------------------------------------------
-- CA18B's hints, with these tools

module Hints {Γ : Ctx} {ks : List ID} (T : Tools Γ ks) (γ : Envᴸ Γ) where

  atomsᵀ : List (ID × Bool) → Problem (size ks)
  atomsᵀ []             = []
  atomsᵀ ((i , b) ∷ bs) = atom (find-one T i) b (atomsᵀ bs)

  announceᵀ : Bits → Problem (size ks)
  announceᵀ nothing   = impossible (size ks)
  announceᵀ (just bs) = atomsᵀ bs

  countᵀ : Var Γ nat → List (Item Γ) → Nat
  countᵀ x []          = 0
  countᵀ x (unit ∷ us) = countᵀ x us
  countᵀ x (at y ∷ us) = one-more (same x y) (countᵀ x us)

  othersᵀ    : Var Γ nat → List (Item Γ) → Range
  others-atᵀ : Bool → Var Γ nat → Range → Range
  othersᵀ x []          = just (0 , 0)
  othersᵀ x (unit ∷ us) = shift (othersᵀ x us)
  othersᵀ x (at y ∷ us) = others-atᵀ (same x y) y (othersᵀ x us)
  others-atᵀ true  y p = p
  others-atᵀ false y p = add-ranges (range-of T y) p

  collectᵀ    : Nat → List (Item Γ) → List (Item Γ) → Bits
  collect-atᵀ : Nat → Bits → Bits → Bits
  collectᵀ r us []          = just []
  collectᵀ r us (unit ∷ js) = collectᵀ r us js
  collectᵀ r us (at x ∷ js) = collect-atᵀ (countᵀ x js) (needs T (othersᵀ x us) (countᵀ x us) r x) (collectᵀ r us js)
  collect-atᵀ zero    bs cs = all-of bs cs
  collect-atᵀ (suc _) bs cs = cs

  bitsᵀ : Left → List (Item Γ) → Bits
  bitsᵀ nothing  us = nothing
  bitsᵀ (just r) us = collectᵀ r us us

  module _ {A : Set} (R : Tree A) where

    plainᵀ : Tree A → Hinted (size ks) A
    plainᵀ (ret v)        = ret v
    plainᵀ (choice i l r) = choice i (plainᵀ l) (plainᵀ r)
    plainᵀ fail           = fail

    endᵀ : Left → Hinted (size ks) A
    endᵀ (just zero)    = plainᵀ R
    endᵀ (just (suc _)) = fail
    endᵀ nothing        = fail

    itemsᵀ  : Left → List (Item Γ) → Hinted (size ks) A
    numberᵀ : Left → Natᴸ → List (Item Γ) → Hinted (size ks) A
    itemsᵀ o []          = endᵀ o
    itemsᵀ o (unit ∷ us) = itemsᵀ (less-one o) us
    itemsᵀ o (at x ∷ us) = under (announceᵀ (bitsᵀ o (at x ∷ us))) (numberᵀ o (valueᴸ x γ) us)
    numberᵀ o zeroᴸ           us = itemsᵀ o us
    numberᵀ o (sucᴸ a)        us = numberᵀ (less-one o) a us
    numberᵀ o (choiceᴺ i l r) us = choice i (numberᵀ o l us) (numberᵀ o r us)
    numberᵀ o failᴺ           us = fail

------------------------------------------------------------------------
-- CA15E's search, with these tools

data Result (A : Set) : Set where
  result : List A → Status → Result A

as-outcome : {A : Set} → Result A → Outcome A
as-outcome (result xs s) = outcome xs s

joined : {A : Set} → Result A → Result A → Result A
joined (result xs s) (result ys t) = result (xs ++ ys) (both s t)

module Walk {Γ : Ctx} {ks : List ID} (T : Tools Γ ks) (k : Nat) {A : Set} where

  -- A subtree that is skipped has its status settled as CA15E does it.
  settled-by : Bool → Nat → Decisions → Hinted (size ks) A → Status
  settled-by true  m δ h = exhausted
  settled-by false m δ h = status (search m δ (erase h))

  walk  : Nat → Decisions → Known (size ks) → Hinted (size ks) A → Result A
  walkC : Maybe Bool → Nat → Decisions → Known (size ks) → ID → Hinted (size ks) A → Hinted (size ks) A → Result A
  walkE : Checked (size ks) → Nat → Decisions → Hinted (size ks) A → Result A
  walk m δ s (ret v)        = result (v ∷ []) exhausted
  walk m δ s (choice i l r) = walkC (decided i δ) m δ s i l r
  walk m δ s fail           = result [] exhausted
  walk m δ s (under cs h)   = walkE (check (size ks) k s cs) m δ h
  walkC (just false) m       δ s i l r = walk m δ s l
  walkC (just true)  m       δ s i l r = walk m δ s r
  walkC nothing      zero    δ s i l r = result [] cut
  walkC nothing      (suc m) δ s i l r = joined
    (walkE (check (size ks) k s (find-all T i false)) m ((i , false) ∷ δ) l)
    (walkE (check (size ks) k s (find-all T i true))  m ((i , true) ∷ δ) r)
  walkE refuted     m δ h = result [] (settled-by (at-most (opens (size ks) (key ks) δ) m) m δ h)
  walkE (open-as s) m δ h = walk m δ s h

  begun : Nat → Hinted (size ks) A → Result A
  begun m h = walk m [] (nothing-known (size ks)) h
