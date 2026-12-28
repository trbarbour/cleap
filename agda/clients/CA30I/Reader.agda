{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30I, the part that runs: a reader of CA19B's plans that asks one index for everything it
-- has to know about names: which side of a split is open, what a block costs, and its conditions.
-- The list of blocks is made on demand, and blocks behind the same splits share the index of these
-- splits. A side that is against a decision isn't entered. There is no proof here.
module CA30I.Reader where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut ; both ; _≤_)
open import CA11C.Compressed using (at)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Contract using (≤-or-more)
open import CA14C.Program using (Keys ; Bits ; Guards)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row)
open import CA19B.Plan using (Plan ; block ; split)
open import CA23G.Cursor using (first-in ; next-in ; ask)
open import CA30I.Known

-- A block that can be entered: how many draws lead to it, what is decided there, and the index of that
record Ready (A : Set) : Set where
  constructor ready
  field
    {here} : Decisions
    draws  : Nat
    index  : Kept here
    width  : Nat
    keys   : Keys width
    guards : Guards width
    result : Bits width → A
open Ready public

-- The blocks of a plan in order, and then `rs`
walk  : {A : Set} {δ : Decisions} → Nat → Kept δ → Plan A → List (Ready A) → List (Ready A)
walkC : {A : Set} {δ : Decisions} → Maybe Bool → Nat → Kept δ → ID → Plan A → Plan A → List (Ready A) → List (Ready A)
walk t K (block n ks gs g) rs = ready t K n ks gs g ∷ rs
walk t K (split i p q)     rs = walkC (at (trie K) i) t K i p q rs
walkC (just false) t K i p q rs = walk t K p rs
walkC (just true)  t K i p q rs = walk t K q rs
walkC nothing      t K i p q rs = walk (suc t) (extend K i false) p (walk (suc t) (extend K i true) q rs)

module _ {A : Set} (f : Nat) where

  data At : Set where
    at-row : (r : Ready A) → Store (width r) → Val (width r) → List (Ready A) → At

  shown : At → A
  shown (at-row r σ ρ rs) = result r (row (width r) ρ)

  Paid : Nat → Set
  Paid p = (p ≤ f) ⊎ (suc f ≤ p)

  seek   : List (Ready A) → Maybe At
  opened : (r : Ready A) → Maybe (Store (width r)) → List (Ready A) → Maybe At
  weighed : (r : Ready A) → Guards (width r) × Nat → List (Ready A) → Maybe At
  paying : (r : Ready A) → Guards (width r) → (p : Nat) → Paid p → List (Ready A) → Maybe At
  seek []       = nothing
  seek (r ∷ rs) = weighed r (told-and-priced (width r) (index r) (keys r)) rs
  weighed r gk rs = paying r (fst gk) (draws r + snd gk) (≤-or-more (draws r + snd gk) f) rs
  paying r cs p (inl _) rs = opened r (store (width r) (cs ++ guards r)) rs
  paying r cs p (inr _) rs = seek rs
  opened r nothing  rs = seek rs
  opened r (just σ) rs = just (at-row r σ (first-in (width r) σ) rs)

  moved : (r : Ready A) → Store (width r) → Maybe (Val (width r)) → List (Ready A) → Maybe At
  moved r σ nothing  rs = seek rs
  moved r σ (just ρ) rs = just (at-row r σ ρ rs)

  after : At → Maybe At
  after (at-row r σ ρ rs) = moved r σ (next-in (width r) σ ρ) rs

  charged : (p : Nat) → Paid p → Status
  charged p (inl _) = exhausted
  charged p (inr _) = cut

  charges : List (Ready A) → Status
  charges []       = exhausted
  charges (r ∷ rs) = both (charged (draws r + snd (told-and-priced (width r) (index r) (keys r))) (≤-or-more (draws r + snd (told-and-priced (width r) (index r) (keys r))) f)) (charges rs)

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  blocks : List (Ready A)
  blocks = walk 0 (start δ) p []

  -- At most `q` answers, and the status of the whole request
  read : Nat → List A
  read q = ask (shown f) (after f) q (seek f blocks)

  ends : Status
  ends = charges f blocks
