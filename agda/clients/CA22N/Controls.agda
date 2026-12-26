{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22N, closed cases with results written by hand, and wrong ways to use the certificate.
module CA22N.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import Kics.Types
open import Kics.Supplies using (own)
open import Meaning.Demand using (∅ ; _▸_ ; nat)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs ; separate)
open import CA21N.Client using (again ; shared-once)
open import CA21N.Programs using (wideᴱ ; wideᴸ)
open import CA21N.Split using (Holds ; split)
open import CA21N.Certified using (Still)
open import CA22N.Bridge
open import CA22N.Queries

field₁ field₂ : Pairᴸ → Tree Nat
field₁ (pairᴸ a _) = observeNat a
field₁ _           = fail
field₂ (pairᴸ _ b) = observeNat b
field₂ _           = fail

client : Closed → Nat → Nat → Outcome (Nat × Nat)
client q p n = source-pairs (verdict q) n [] (value q p)

ordinary : Closed → Nat → Nat → Outcome (Nat × Nat)
ordinary q p n = search n [] (observePair (value q p))

-- Every second number gets the whole limit again.
fixed-limit : Closed → Nat → Nat → Outcome (Nat × Nat)
fixed-limit q p n = shared-once n n [] (field₁ (value q p)) (field₂ (value q p))

------------------------------------------------------------------------
-- 1. Two draws. The first number costs one unit, and the second one 2, 2 or 1.

loose-all : client loose 1 3 ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted
loose-all = refl
-- With two units one is left for each second number, and with the whole limit two would be.
loose-two : (client loose 1 2 ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) cut)
          × (fixed-limit loose 1 2 ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted)
loose-two = refl , refl
loose-trace : source-traces (verdict loose) 2 [] (value loose 1)
            ≡ outcome (trace (1 , 0) ((_ , true) ∷ (_ , false) ∷ []) 0 ∷ trace (0 , 0) ((_ , true) ∷ (_ , true) ∷ []) 0 ∷ []) cut
loose-trace = refl

-- So the two clients answer different questions.
OneLimit : Set
OneLimit = (q : Closed) (p n : Nat) → verdict q ≡ true → fixed-limit q p n ≡ ordinary q p n
limits-differ : OneLimit → ⊥
limits-differ h with cong status (h loose 1 2 refl)
... | ()

------------------------------------------------------------------------
-- 2. A shared argument. Plain, it does no harm. Drawn by the caller, it is in both fields.

beside-plain : client beside 1 9 ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ []) exhausted
beside-plain = refl
captured-right : client captured 1 9 ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted
captured-right = refl
-- Used all the same, the product would forget what the first number decided.
captured-wrong : size (answers (source-pairs true 9 [] (value captured 1))) ≡ 9
captured-wrong = refl

------------------------------------------------------------------------
-- 3. A dependent draw

triangle-right : client triangle 1 9 ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 0) ∷ []) exhausted
triangle-right = refl
triangle-wrong : size (answers (source-pairs true 9 [] (value triangle 1))) ≡ 6
triangle-wrong = refl

-- Wrong: the verdict isn't asked.
AlwaysYes : Set
AlwaysYes = (q : Closed) (p n : Nat) → source-pairs true n [] (value q p) ≡ ordinary q p n
verdict-matters : AlwaysYes → ⊥
verdict-matters h with cong (λ o → size (answers o)) (h triangle 1 9)
... | ()

------------------------------------------------------------------------
-- 4. One open term, two callers

open-pairs : Bool → Nat → Pairᴸ → Outcome (Nat × Nat)
open-pairs c n t = source-pairs c n [] t

apart-right : open-pairs (split 2 wideᴱ apart-known) 9 (apart-value 1) ≡ search 9 [] (observePair (apart-value 1))
apart-right = refl
-- One argument for both parameters: the product isn't right, and the check on the source says so.
same-refused : (split 2 wideᴱ same-known ≡ false) × (separate (field₁ (same-value 1)) (field₂ (same-value 1)) ≡ false)
same-refused = refl , refl
same-counts : (size (answers (open-pairs false 9 (same-value 1))) ≡ 9) × (size (answers (open-pairs true 9 (same-value 1))) ≡ 15)
same-counts = refl , refl

-- Wrong: a caller that calls its open arguments plain. The check would say yes, and the
-- evidence can't be given.
plain-claim : split 0 wideᴱ (Still Two) ≡ true
plain-claim = refl
false-claim : Holds Two 0 tt (Still Two) ((tt , first-draw 1) , first-draw 1) → ⊥
false-claim ((_ , h) , _) = h _ (inl refl)

-- Wrong as well: two names for one draw. Then the regions aren't apart.
two-names : Holds Two 2 regions apart-known ((tt , first-draw 1) , first-draw 1) → ⊥
two-names (_ , h) = no (h _ (inl refl))
  where
  no : _ → ⊥
  no (inl (inl ()))
  no (inl (inr (() , _)))
  no (inr (_ , b)) = snd owned _ (inr (own first-supply)) b

------------------------------------------------------------------------
-- 5. What the check on the source refuses, CA20L's test on the trees may allow. With the bound 0
-- `captured` has no key at all.

too-careful : (verdict captured ≡ false) × (separate (field₁ (value captured 0)) (field₂ (value captured 0)) ≡ true)
too-careful = refl , refl
