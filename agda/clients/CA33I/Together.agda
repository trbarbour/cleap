{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33I, the part that runs: several places of one request in one text. CA32I writes the plan, the fuel and
-- the first decisions with each place. Here they are written once, as a header, and behind them the places,
-- how many and then each one. What is wrong with the text or its header is said once for all. A place that
-- the request doesn't have is only missing itself, and its neighbours stand. No proof is here.
module CA33I.Together where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (Route)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (Place ; place ; back ; same-nat ; same-given)
open import CA31T.Index using (Index)
open import CA31T.Readers using (place-at)
open import CA32I.Codec
open import CA32I.Saved using (Code ; meaning ; code ; same-plan ; Here)
open import CA32T.Reader
open import CA33I.Whole

------------------------------------------------------------------------
-- 1. What is stored

record Header : Set where
  constructor header
  field
    version : Nat                    -- of this format, and of what CA32I's version stands for
    plan    : Code
    fuel    : Nat
    given   : Decisions
open Header public

-- A place without the request that it belongs to
record Spot : Set where
  constructor spot
  field
    choices : Route
    row     : List Bool

record Bundle : Set where
  constructor bundle
  field
    head  : Header
    spots : List Spot
open Bundle public

-- CA32I's own texts begin with 1.
this-version : Nat
this-version = 2

headers : Codec Header
headers = through (λ (header v c f δ) → v , (c , (f , δ))) (λ (v , (c , (f , δ))) → just (header v c f δ)) (λ _ → refl) (number and (code and (number and decisions)))

one-spot : Codec Spot
one-spot = through (λ (spot π bs) → π , bs) (λ (π , bs) → just (spot π bs)) (λ _ → refl) (decisions and listed one-bit)

format : Codec Bundle
format = through (λ (bundle h zs) → h , zs) (λ (h , zs) → just (bundle h zs)) (λ _ → refl) (headers and listed one-spot)

open Whole format public

present : {A : Set} → List (Maybe A) → List A
present []             = []
present (nothing ∷ xs) = present xs
present (just x ∷ xs)  = x ∷ present xs

------------------------------------------------------------------------
-- 2. Going back. The caller says what the request is.

-- What can be wrong with the whole text. A missing place isn't among it.
data Unfit : Set where
  malformed other-version other-plan other-run : Unfit

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    p = meaning c

  untyped : Place f δ p → Spot
  untyped (place π bs) = spot π bs

  text-of-all : List (Place f δ p) → List Symbol
  text-of-all xs = encode (bundle (header this-version c f δ) (map untyped xs))

  -- `nothing` for a place that the request doesn't have
  stands : Spot → Maybe (Here c f δ)
  stands (spot π bs) = back f δ p (place π bs)

  -- The version, the plan and the run are each compared once.
  compared : Bool → Bool → Bool → List Spot → Unfit ⊎ List (Maybe (Here c f δ))
  compared false _     _     zs = inl other-version
  compared true  false _     zs = inl other-plan
  compared true  true  false zs = inl other-run
  compared true  true  true  zs = inr (map stands zs)

  same-run : Nat → Decisions → Bool
  same-run g ε = same-nat g f && same-given ε δ

  known : Maybe Bundle → Unfit ⊎ List (Maybe (Here c f δ))
  known nothing                            = inl malformed
  known (just (bundle (header v d g ε) zs)) = compared (v == this-version) (same-plan c d) (same-run g ε) zs

  opened : List Symbol → Unfit ⊎ List (Maybe (Here c f δ))
  opened text = known (decode text)

  ----------------------------------------------------------------------
  -- 3. Rows that were asked for by number. A number without a row leaves no place behind.

  module _ {m : Nat} {ws : Keys m} where

    placed : Index m ws δ p → Told c f δ m ws → Place f δ p
    placed I ((ρ , _) , _) = place-at m ws δ f p I ρ

    -- CA32T's replies, in its chunks and with its kept levels. Their single texts are never written.
    text-of-rows : {d : Nat} → Caches c f δ m ws d → Nat → List Nat → List Symbol
    text-of-rows C s ks = text-of-all (map (placed (Caches.splits-of C)) (present (numbered c f δ m ws C s ks)))
