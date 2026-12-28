{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31G for CA27F's blocks. The visible tuples have the weights. The mass of a block is the sum over
-- its different tuples, however many rows show each. The limits come from the masses of blocks, pairs and
-- triples, and CA30D's numbers are those for the weight 1.
module CA31G.OfBlocks where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Var ; Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA13H.Store using (Store)
open import CA18H.Lists using (total ; total-const ; total-same)
open import CA24K.Classes using (as-row)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; names ; selected ; joint ; tuples)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA30D.Triples using (Plan ; prefixes ; module Corrected ; module Blocks)
open import CA30G.Exact using (same-tuple)
open import CA30G.Represent using (free ; Names ; Pairs ; signs-of ; oriented ; between ; fibre-by)
open import CA31G.Combine
open import CA31G.Exact

private variable
  j n : Nat

module Tuples {j : Nat} = Weighed (val-discrete j) Shows (λ b → shown b , shown-lists b) joint joint-exact
open Tuples public using (Some ; Connected ; Two ; Linked)

mass : (Val j → Nat) → Block j → Nat
mass w b = total w (shown b)

------------------------------------------------------------------------
-- 1. One weight for each tuple

module _ (w : Val j → Nat) (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some w as) us) where
  open Sums joint (mass w)
  open Corrected joint (mass w)

  forest-masses : (F : Forest n) → (total w us + edges F as ≤ singles as) × (singles as ≤ total w us + pairs as)
  forest-masses F = Tuples.mass-upper w as us U F , Tuples.mass-lower w as us U

  triple-masses : (Q : Plan n) → singles as + triples Q as ≤ total w us + pairs as
  triple-masses = Tuples.mass-corrected w as us U

  limits : (F : Forest n) (Q : Plan n) → (at-least as ≤ corrected Q as) × ((corrected Q as ≤ total w us) × (total w us ≤ at-most F as))
  limits = Tuples.mass-between w as us U

  -- Equal just when each tuple of positive weight hangs together. Tuples that weigh nothing don't matter.
  triple-equal : (Q : Plan n) → (singles as + triples Q as ≡ total w us + pairs as) ⇔ ((v : Val j) → 1 ≤ w v → Linked w Q as v)
  triple-equal = Tuples.corrected-when w as us U

  upper-equal : (F : Forest n) → (total w us ≡ at-most F as) ⇔ ((v : Val j) → 1 ≤ w v → Connected w F as v)
  upper-equal = Tuples.upper-when w as us U

------------------------------------------------------------------------
-- 2. All weights 1: the numbers of CA27F, and so CA30D's inequality

times-one : (k : Nat) → k * 1 ≡ k
times-one zero    = refl
times-one (suc k) = cong suc (times-one k)

unit : {A : Set} (xs : List A) → total (λ _ → 1) xs ≡ size xs
unit xs = trans (total-const 1 xs) (times-one (size xs))

unit-mass : (b : Block j) → mass (λ _ → 1) b ≡ tuples b
unit-mass b = trans (unit (shown b)) (tuples-right b (shown b) (shown-lists b))

module _ {j : Nat} where
  private
    module One = Same {Block j} joint (mass λ _ → 1) tuples (λ _ → ⊤) (λ _ _ _ → tt) (λ b _ → unit-mass b)
    module W   = Sums {Block j} joint (mass λ _ → 1)
    module V   = Corrected {Block j} joint (mass λ _ → 1)
    module S   = Sums {Block j} joint tuples

    all : {n : Nat} (as : Family (Block j) n) → Every (λ _ → ⊤) as
    all {zero}  _        = tt
    all {suc n} (as , _) = all as , tt

  -- Each sum by itself
  unit-sums : (as : Family (Block j) n) (F : Forest n) (Q : Plan n)
            → (W.singles as ≡ S.singles as) × ((W.edges F as ≡ S.edges F as) × ((W.pairs as ≡ S.pairs as) × (V.triples Q as ≡ Blocks.triples Q as)))
  unit-sums as F Q = One.singles-same as (all as) , One.edges-same F as (all as) , One.pairs-same as (all as) , One.triples-same Q as (all as)

  -- CA30D's `triple-inequality` again, from the masses
  unit-triples : (as : Family (Block j) n) (us : List (Val j)) → Lists (Some (λ _ → 1) as) us → (Q : Plan n) → S.singles as + Blocks.triples Q as ≤ size us + S.pairs as
  unit-triples as us U Q = subst₂ (One.singles-same as (all as)) (One.triples-same Q as (all as)) (unit us) (One.pairs-same as (all as)) (triple-masses (λ _ → 1) as us U Q)
    where
    subst₂ : {a a′ b b′ c c′ e e′ : Nat} → a ≡ a′ → b ≡ b′ → c ≡ c′ → e ≡ e′ → a + b ≤ c + e → a′ + b′ ≤ c′ + e′
    subst₂ refl refl refl refl l = l

------------------------------------------------------------------------
-- 3. Blocks that bring their weights. The limits come only with a common weight for each tuple.

module Own {j : Nat} = Common (val-discrete j) Shows (λ b → shown b , shown-lists b) joint joint-exact
open Own public using (Clash ; Fits ; together ; own-mass ; combine ; weight-of ; no-common ; own-limits)

WeightedBlock : Nat → Set
WeightedBlock j = Weighted (Val j) (Block j)

record Limits : Set where
  constructor from-to
  field
    lowest highest : Nat
open Limits public

-- By the blocks' own weights, which is right only without a clash
unchecked : Forest n → Family (WeightedBlock j) n → Limits
unchecked F xs = from-to (Corrected.corrected together own-mass (prefixes F) xs) (Sums.at-most together own-mass F xs)

limits-by : (F : Forest n) (xs : Family (WeightedBlock j) n) → Every (Fits (weight-of xs)) xs ⊎ Clash xs → Maybe Limits
limits-by F xs (inl _) = just (unchecked F xs)
limits-by F xs (inr _) = nothing

limits-of : Forest n → Family (WeightedBlock j) n → Maybe Limits
limits-of F xs = limits-by F xs (combine xs)

module _ {j n : Nat} (F : Forest n) (xs : Family (WeightedBlock j) n) where

  -- With a common weight there are limits, and with a clash there are none.
  answered : (w : Val j → Nat) → Every (Fits w) xs → limits-of F xs ≡ just (unchecked F xs)
  answered w h = by (combine xs)
    where
    by : (c : Every (Fits (weight-of xs)) xs ⊎ Clash xs) → limits-by F xs c ≡ just (unchecked F xs)
    by (inl _) = refl
    by (inr c) = ⊥-elim (no-common xs c w h)

  no-limits : Clash xs → limits-of F xs ≡ nothing
  no-limits c = by (combine xs)
    where
    by : (r : Every (Fits (weight-of xs)) xs ⊎ Clash xs) → limits-by F xs r ≡ nothing
    by (inl h) = ⊥-elim (no-common xs c (weight-of xs) h)
    by (inr _) = refl

  -- The limits hold for the union, weighed by any common weight.
  limits-right : (w : Val j → Nat) → Every (Fits w) xs → (us : List (Val j)) → Lists (Own.W.Some w xs) us → (lowest (unchecked F xs) ≤ total w us) × (total w us ≤ highest (unchecked F xs))
  limits-right w h us U = own-limits w xs h us U F (prefixes F)

------------------------------------------------------------------------
-- 4. Weights from CA30G: a signed name and two weights for each free class of the block

or-zero : Maybe Nat → Nat
or-zero nothing  = 0
or-zero (just k) = k

module _ (b : Block j) (σ : Store (names b)) where
  private
    w = names b
    c = free w σ
    r = as-row w j (selected b)

  -- A tuple weighs what all its rows weigh together, so a hidden class counts with the sum of its two weights.
  by-signs : Names w c → Pairs c → WeightedBlock j
  by-signs R P = weighted b λ v → or-zero (fibre-by w j σ r R P v)

  -- Other signed names, with the pairs turned to match: the same weight for each tuple, and the same mass
  relabelled : (R R′ : Names w c) (S S′ : Val c) → signs-of w σ R ≡ just S → signs-of w σ R′ ≡ just S′ → (P : Pairs c)
             → (v : Val j) → gives (by-signs R′ (oriented c (between c S S′) P)) v ≡ gives (by-signs R P) v
  relabelled R R′ S S′ e e′ P v = cong or-zero (same-tuple w j σ r R R′ S S′ e e′ P v)

  relabelled-mass : (R R′ : Names w c) (S S′ : Val c) → signs-of w σ R ≡ just S → signs-of w σ R′ ≡ just S′ → (P : Pairs c)
                  → own-mass (by-signs R′ (oriented c (between c S S′) P)) ≡ own-mass (by-signs R P)
  relabelled-mass R R′ S S′ e e′ P = total-same _ _ (shown b) λ v _ → relabelled R R′ S S′ e e′ P v

  -- So a relabelled block fits just where it did.
  relabelled-fits : (R R′ : Names w c) (S S′ : Val c) → signs-of w σ R ≡ just S → signs-of w σ R′ ≡ just S′ → (P : Pairs c) (m : Val j → Nat)
                  → Fits m (by-signs R P) → Fits m (by-signs R′ (oriented c (between c S S′) P))
  relabelled-fits R R′ S S′ e e′ P m h v p = trans (relabelled R R′ S S′ e e′ P v) (h v p)
