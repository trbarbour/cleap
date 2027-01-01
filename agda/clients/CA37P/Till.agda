{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, the caller. A customer pays an order exactly, with `bundle`. The till knows the price and the fee as numbers, and it has answers
-- from the customer before the search begins: some about the draws, in CA34A's words, and maybe whether the fee is due.
module CA37P.Till where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅ ; _▸_ ; nat)
open import Search.Programs using (numᴸ)
open import CA19F.Queries using (bundle-offer)
open import CA34A.Asked renaming (Said to Answers) using ()
open import CA34Q.Mapped using (numbers ; derived-names)
open import Kics.Bag using (trans ; cong)
open import CA28O.Preset using (resolve ; pick)
open import Link.States using (decided-here)
open import CA36P.Right using (numeral-stays)
open import CA36P.Caller using (Amount ; number ; ask-after)
import CA36P.Caller as Before
open import CA37P.Route

-- Bounds and what is due
Arguments : Set
Arguments = Envᴸ (∅ ▸ nat ▸ nat ▸ nat)

with-due : Nat → Natᴸ → Nat → Arguments
with-due b a c = ((tt , numᴸ b) , a) , numᴸ c

-- The two amounts, as the source programs of CA37P.Order make them at the place r
fee-added : Supply → Nat → Nat → Natᴸ
fee-added r p e = (left (left (right (right r))) +ᴸ numᴸ p) (numᴸ e)

fee-maybe : Supply → Nat → Nat → Natᴸ
fee-maybe r p e = choiceᴺ (left r) (numᴸ p) ((left (right (left r)) +ᴸ numᴸ p) (numᴸ e))

due : Bool → Nat → Nat → Nat
due false p e = p
due true  p e = p + e

-- Two numerals make the numeral of their sum. The compiled program never looks at this proof.
plus-right : (s : Supply) (a b : Nat) → (s +ᴸ numᴸ a) (numᴸ b) ≡ numᴸ (a + b)
plus-right s zero    b = refl
plus-right s (suc a) b = more (plus-right (left (left s)) a b)
  where
  more : {a b : Natᴸ} → a ≡ b → sucᴸ a ≡ sucᴸ b
  more refl = refl

-- After the answer about the fee, which comes first among the decisions, the amount is a number.
fee-settled : (r : Supply) (p e : Nat) (f : Bool) (δ : Decisions) → resolve ((left r , f) ∷ δ) (fee-maybe r p e) ≡ numᴸ (due f p e)
fee-settled r p e f δ = by f (decided-here (left r) f δ)
  where
  ε = (left r , f) ∷ δ
  more = (left (right (left r)) +ᴸ numᴸ p) (numᴸ e)
  picked : Maybe Bool → Natᴸ
  picked d = pick d (resolve ε (numᴸ p)) (resolve ε more) (choiceᴺ (left r) (resolve ε (numᴸ p)) (resolve ε more))
  by : (g : Bool) → decided (left r) ε ≡ just g → picked (decided (left r) ε) ≡ numᴸ (due g p e)
  by false h = trans (cong picked h) (numeral-stays ε p)
  by true  h = trans (cong picked h) (trans (cong (resolve ε) (plus-right (left (right (left r))) p e)) (numeral-stays ε (p + e)))

-- `k` is the solver's budget and `m` the fuel.
module _ (k m b c : Nat) (l : Answers) where

  -- What is due is a number that the caller has.
  typed : Supply → Nat → Outcome (Nat × Nat)
  typed s t = ask-after k m bundle-offer s (numbers b t c) (number (t , refl)) (derived-names s b t c l)

  module _ (r : Supply) (p e : Nat) where

    -- Price and fee: the lifted sum, with the number that it is, and without
    added added-computed : Outcome (Nat × Nat)
    added          = ask-after k m bundle-offer (left r) (with-due b (fee-added r p e) c) (number (p + e , plus-right (left (left (right (right r)))) p e)) (derived-names (left r) b (p + e) c l)
    added-computed = ask-after k m bundle-offer (left r) (with-due b (fee-added r p e) c) Before.computed (derived-names (left r) b (p + e) c l)

    -- The customer's answers, with the one about the fee
    all-answers : Bool → Decisions
    all-answers f = (left r , f) ∷ derived-names (left (right r)) b (due f p e) c l

    settles : (f : Bool) → Settled-amount bundle-offer (with-due b (fee-maybe r p e) c) (all-answers f)
    settles f = number-after (due f p e , fee-settled r p e f (derived-names (left (right r)) b (due f p e) c l))

    -- The fee is the customer's choice, and all answers go to the search: by the new route, and as the landed clients do it
    late late-computed : Bool → Outcome (Nat × Nat)
    late f          = ask-settled k m bundle-offer (left (right r)) (with-due b (fee-maybe r p e) c) (all-answers f) (settles f)
    late-computed f = ask-after k m bundle-offer (left (right r)) (with-due b (fee-maybe r p e) c) Before.computed (all-answers f)

    -- The caller applies this one answer itself, before it asks. The amount is a number then.
    early : Bool → Outcome (Nat × Nat)
    early f = typed (left (right r)) (due f p e)

    -- Nobody answered whether the fee is due.
    open-fee : Outcome (Nat × Nat)
    open-fee = ask-after k m bundle-offer (left (right r)) (with-due b (fee-maybe r p e) c) Before.computed (derived-names (left (right r)) b p c l)
