{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B: faulty providers and a faulty reader, and the tests that catch them.
-- Each fault keeps the bag, so a test of the bag alone accepts all three.
module CA10B.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (SameBag; equal)
open import CA10B.Provider
open import CA10B.Reader
open import CA10B.Mirror using (mirror)
open import CA10B.Examples using (i; twice)

------------------------------------------------------------------------
-- 1. Reversed bits when writing: each child inherits the decision of the other.
-- What the runtime reads, `true` for right, is unchanged.

search¹  : {A : Set} → Nat → Decisions → Tree A → Outcome A
searchC¹ : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
search¹ n δ (ret v)        = outcome (v ∷ []) exhausted
search¹ n δ (choice i l r) = searchC¹ (decided i δ) n δ i l r
search¹ n δ fail           = outcome [] exhausted
searchC¹ (just false) n       δ i l r = search¹ n δ l
searchC¹ (just true)  n       δ i l r = search¹ n δ r
searchC¹ nothing      zero    δ i l r = outcome [] cut
searchC¹ nothing      (suc n) δ i l r = join (search¹ n ((i , false) ∷ δ) r) (search¹ n ((i , true) ∷ δ) l)

-- Each leaf is labelled with the way to it. A client that sees only the number at
-- the end can't tell the leaves `left, right` and `right, right` apart.
Way : Set
Way = Bool × Bool

ways : Tree Way
ways = choice i (choice i (ret (false , false)) (ret (false , true))) (choice i (ret (true , false)) (ret (true , true)))

number : Way → Nat
number (_ , false) = 0
number (_ , true)  = 1

labels-right : answers (searchᴿ 1 [] ways) ≡ (true , true) ∷ (false , false) ∷ []
labels-right = refl

-- The fault goes left and then right with one choice, which no source run does.
labels-wrong : answers (search¹ 1 [] ways) ≡ (true , false) ∷ (false , true) ∷ []
labels-wrong = refl

exchange : {A : Set} (x y : A) → SameBag (x ∷ y ∷ []) (y ∷ x ∷ [])
exchange x y v = iso turn turn back back
  where
  turn : {P Q : Set} → P ⊎ (Q ⊎ ⊥) → Q ⊎ (P ⊎ ⊥)
  turn (inl p)       = inr (inl p)
  turn (inr (inl q)) = inl q
  back : {P Q : Set} (m : P ⊎ (Q ⊎ ⊥)) → turn (turn m) ≡ m
  back (inl p)       = refl
  back (inr (inl q)) = refl

bag-survives : SameBag (answers (search¹ 1 [] (mapᵀ number ways))) (answers (searchᴿ 1 [] (mapᵀ number ways)))
bag-survives = exchange 0 1

no-reader : ({w : Way} → w ∈ answers (search¹ 1 [] ways) → Derivation [] ways w) → ⊥
no-reader f with f {true , false} (inl refl)
... | inl ()
... | inr ()

------------------------------------------------------------------------
-- 2. Reversed bits when writing AND reading. From no decisions this renames the
-- bits and nothing else. A decision that a caller made is followed to the wrong side.

search²  : {A : Set} → Nat → Decisions → Tree A → Outcome A
searchC² : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
search² n δ (ret v)        = outcome (v ∷ []) exhausted
search² n δ (choice i l r) = searchC² (decided i δ) n δ i l r
search² n δ fail           = outcome [] exhausted
searchC² (just true)  n       δ i l r = search² n δ l
searchC² (just false) n       δ i l r = search² n δ r
searchC² nothing      zero    δ i l r = outcome [] cut
searchC² nothing      (suc n) δ i l r = join (search² n ((i , false) ∷ δ) r) (search² n ((i , true) ∷ δ) l)

from-none : answers (search² 1 [] ways) ≡ answers (searchᴿ 1 [] ways)
from-none = refl

coin : Tree Nat
coin = choice i (ret 0) (ret 1)

from-left : (answers (searchᴿ 0 ((i , false) ∷ []) coin) ≡ 0 ∷ []) × (answers (search² 0 ((i , false) ∷ []) coin) ≡ 1 ∷ [])
from-left = refl , refl

no-reader² : ({v : Nat} → v ∈ answers (search² 0 ((i , false) ∷ []) coin) → Derivation ((i , false) ∷ []) coin v) → ⊥
no-reader² f with f {1} (inl refl)
... | ()

------------------------------------------------------------------------
-- 3. The right provider with a reader that has kept the left-first order: it calls
-- the front of the list the left child. For equal values it has the type of a
-- reader, and it is even one to one.

crossed : {v : Nat} → v ∈ answers (searchᴿ 1 [] twice) → Derivation [] twice v
crossed (inl p)       = inl p
crossed (inr (inl p)) = inr p

crossed-once : {v : Nat} (m m′ : v ∈ answers (searchᴿ 1 [] twice)) → crossed m ≡ crossed m′ → m ≡ m′
crossed-once m m′ e = trans (sym (back m)) (trans (cong uncross e) (back m′))
  where
  uncross : {v : Nat} → Derivation [] twice v → v ∈ answers (searchᴿ 1 [] twice)
  uncross (inl p) = inl p
  uncross (inr p) = inr (inl p)
  back : {v : Nat} (m : v ∈ answers (searchᴿ 1 [] twice)) → uncross (crossed m) ≡ m
  back (inl p)       = refl
  back (inr (inl p)) = refl

-- The agreement that `same-label` proves of `readᴿ` is what it doesn't have.
KeepsLabels : ({v : Nat} → v ∈ answers (searchᴿ 1 [] twice) → Derivation [] twice v) → Set
KeepsLabels reader = {v : Nat} (m : v ∈ answers (search 1 [] twice)) → reader (to (mirror 1 [] twice) m) ≡ sound 1 [] twice m

crossed-fails : KeepsLabels crossed → ⊥
crossed-fails f with f {0} (inl refl)
... | ()
