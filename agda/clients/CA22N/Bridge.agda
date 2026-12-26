{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22N, from the source's certificate to the priced product. CA21N reads off a source term
-- that the two fields of a pair share no key. CA20L's product asks for just that, and gives every
-- first answer the fuel that it has left. The program comes with its environment, which may hold
-- open choices. If the check says no, the whole program is searched in the ordinary way.
module CA22N.Bridge where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import Link.Read using (Envᴸ ; insideᴺ)
open import Link.Translate using (Tr)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
import CA20L.Product as Product
open Product using (pair ; product ; product-right)
import CA21N.Split as Source
open Source using (Known ; Regions ; Own ; Holds ; Foreign-to ; Independent ; Parted ; parted ; observed-key ; split)

private variable
  A B C X : Set

------------------------------------------------------------------------
-- The two predicates on trees say the same.

to-product : (t : Tree A) (u : Tree B) → Source.Separate t u → Product.Separate t u
to-product t u s = s

to-source : (t : Tree A) (u : Tree B) → Product.Separate t u → Source.Separate t u
to-source t u s = s

-- What the certificate has: fields without a common key. Their trees have none either.
fields-separate : (a b : Natᴸ) → ((i : ID) → insideᴺ i a → insideᴺ i b → ⊥) → Product.Separate (observeNat a) (observeNat b)
fields-separate a b no = to-product (observeNat a) (observeNat b) λ i x y → no i (observed-key i a x) (observed-key i b y)

------------------------------------------------------------------------
-- The client, for any observer that CA20L's product can serve. It needs the verdict to run, and
-- no certificate. Only a pair that stands there is taken apart.

module Run (f : Decisions → Nat → X) (use : Decisions → Nat → Nat → X → C) (h : Worker (Nat × Nat) C) where

  by-verdict : Bool → Nat → Decisions → Pairᴸ → Outcome C
  by-verdict true  n δ (pairᴸ a b)     = product f use n δ (observeNat a) (observeNat b)
  by-verdict true  n δ (choiceᴾ i l r) = walk h n [] δ (observePair (choiceᴾ i l r))
  by-verdict true  n δ failᴾ           = walk h n [] δ (observePair failᴾ)
  by-verdict false n δ t               = walk h n [] δ (observePair t)

  module _ (fits : (m : Nat) (own₁ own₂ : Decisions) (a b : Nat) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b))) where

    from-parted : (t : Pairᴸ) → Parted (nat ⊗ nat) t → (n : Nat) (δ : Decisions) → by-verdict true n δ t ≡ walk h n [] δ (observePair t)
    from-parted (pairᴸ a b)     (p , q , e , no) n δ = product-right f use h fits (observeNat a) (observeNat b)
      (fields-separate a b λ i x y → no i (at-first e x) (at-second e y)) n δ
      where
      at-first : pairᴸ a b ≡ pairᴸ p q → {i : ID} → insideᴺ i a → insideᴺ i p
      at-first e = moved e (λ { (pairᴸ x _) → x ; _ → failᴺ })
        where
        moved : {s t : Pairᴸ} → s ≡ t → (g : Pairᴸ → Natᴸ) {i : ID} → insideᴺ i (g s) → insideᴺ i (g t)
        moved refl g o = o
      at-second : pairᴸ a b ≡ pairᴸ p q → {i : ID} → insideᴺ i b → insideᴺ i q
      at-second e = moved e (λ { (pairᴸ _ y) → y ; _ → failᴺ })
        where
        moved : {s t : Pairᴸ} → s ≡ t → (g : Pairᴸ → Natᴸ) {i : ID} → insideᴺ i (g s) → insideᴺ i (g t)
        moved refl g o = o
    from-parted (choiceᴾ i l r) p                n δ = refl
    from-parted failᴾ           p                n δ = refl

    -- For every source term, every program that translates it, every environment of which the
    -- caller has said truly what it holds, all fuel and all decisions
    by-source-right : {Γ : Ctx} {e : Exp Γ (nat ⊗ nat)} {g : Envᴸ Γ → Pairᴸ} {R : _} → Tr Γ (nat ⊗ nat) e g R
                    → (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ) → Own k rs → Holds Γ k rs ks γ → Foreign-to k rs R
                    → (n : Nat) (δ : Decisions) → by-verdict (split k e ks) n δ (g γ) ≡ walk h n [] δ (observePair (g γ))
    by-source-right {e = e} {g} t k rs ks γ own holds foreign n δ = go (split k e ks) refl
      where
      go : (c : Bool) → split k e ks ≡ c → by-verdict c n δ (g γ) ≡ walk h n [] δ (observePair (g γ))
      go true  yes = from-parted (g γ) (parted t k rs ks γ own holds foreign yes) n δ
      go false _   = refl

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and the fuel they have left

module Pairs  = Run (λ _ b → b) (λ _ a _ b → a , b) values
module Traces = Run (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

source-pairs : Bool → Nat → Decisions → Pairᴸ → Outcome (Nat × Nat)
source-pairs = Pairs.by-verdict

source-traces : Bool → Nat → Decisions → Pairᴸ → Outcome (Trace (Nat × Nat))
source-traces = Traces.by-verdict

module _ {Γ : Ctx} {e : Exp Γ (nat ⊗ nat)} {g : Envᴸ Γ → Pairᴸ} {R : _} (t : Tr Γ (nat ⊗ nat) e g R)
  (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ) (own : Own k rs) (holds : Holds Γ k rs ks γ) (foreign : Foreign-to k rs R)
  (n : Nat) (δ : Decisions) where

  pairs-by-source : source-pairs (split k e ks) n δ (g γ) ≡ search n δ (observePair (g γ))
  pairs-by-source = trans (Pairs.by-source-right (λ _ _ _ _ _ → refl) t k rs ks γ own holds foreign n δ) (walk-search n [] δ (observePair (g γ)))

  traces-by-source : source-traces (split k e ks) n δ (g γ) ≡ traced n δ (observePair (g γ))
  traces-by-source = trans (Traces.by-source-right (λ _ _ _ _ _ → refl) t k rs ks γ own holds foreign n δ) (walk-traced n δ (observePair (g γ)))

-- With a certificate in hand, whatever it comes from
module _ (t : Pairᴸ) (c : Independent t) (n : Nat) (δ : Decisions) where
  open Independent c

  certified-pairs : Product.pairs n δ (observeNat left-part) (observeNat right-part) ≡ search n δ (observePair t)
  certified-pairs = trans (Product.pairs-right _ _ (to-product (observeNat left-part) (observeNat right-part) no-key) n δ) (on-tree (sym as-paired))
    where
    on-tree : {u v : Tree (Nat × Nat)} → u ≡ v → search n δ u ≡ search n δ v
    on-tree refl = refl
