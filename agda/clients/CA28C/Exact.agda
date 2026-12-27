{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C, the price of one row of choices with different keys, after any decisions. An
-- ordinary search ends exactly if it has fuel for `remaining`, and that is the most that a
-- continuation asks for. The count of open keys is too high by the hidden ones.
module CA28C.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA15E.Prune using (if-open)
open import CA18B.Hints using (size; key)
open import CA18B.Justified using (Known-key)
open import CA22L.Cost using (price)
open import CA27B.Numbers using (go-on)
open import CA27B.Path using (Open)
open import CA28C.Hides
open import CA28C.Price

------------------------------------------------------------------------
-- 1. Ordinary search

another-price : (i : ID) (b : Bool) (δ : Decisions) (is : List ID) → Fresh i is → remaining ((i , b) ∷ δ) is ≡ remaining δ is
another-price i b δ []       f       = refl
another-price i b δ (j ∷ js) (f , g) rewrite another j i b δ f | another-price i b δ js g = refl

module _ where
  private
    joined : (p : Status) → Exhausted p → Exhausted (both exhausted p)
    joined exhausted _ = tt

  -- Fuel for the price is enough.
  enough : (m : Nat) (δ : Decisions) (is : List ID) → Apart is → remaining δ is ≤ m → Exhausted (status (search m δ (rungs is)))
  enough m δ []       a       p = tt
  enough m δ (i ∷ is) (f , a) p with decided i δ
  ... | just false = tt
  ... | just true  = enough m δ is a p
  enough zero    δ (i ∷ is) (f , a) () | nothing
  enough (suc m) δ (i ∷ is) (f , a) p  | nothing = joined _ (enough m ((i , true) ∷ δ) is a (subst (_≤ m) (sym (another-price i true δ is f)) p))

  -- With less the search is cut.
  needed : (m : Nat) (δ : Decisions) (is : List ID) → Apart is → Exhausted (status (search m δ (rungs is))) → remaining δ is ≤ m
  needed m δ []       a       x = tt
  needed m δ (i ∷ is) (f , a) x with decided i δ
  ... | just false = tt
  ... | just true  = needed m δ is a x
  needed zero    δ (i ∷ is) (f , a) () | nothing
  needed (suc m) δ (i ∷ is) (f , a) x  | nothing = subst (_≤ m) (another-price i true δ is f) (needed m ((i , true) ∷ δ) is a (snd (both-exhausted _ _ x)))

------------------------------------------------------------------------
-- 2. Paths: how many choices the path of `e` comes to whose keys are open

pays  : {A : Set} → Assignment → Decisions → Tree A → Nat
paysC : {A : Set} → Bool → Assignment → Decisions → Tree A → Tree A → Nat
pays e δ (ret _)        = 0
pays e δ (choice i l r) = if-open (decided i δ) (paysC (e i) e δ l r)
pays e δ fail           = 0
paysC false e δ l r = pays e δ l
paysC true  e δ l r = pays e δ r

no-more : (δ : Decisions) (is : List ID) (e : Assignment) → Agrees δ e → pays e δ (rungs is) ≤ remaining δ is
no-more δ []       e g = tt
no-more δ (i ∷ is) e g with decided i δ | g i
... | just false | h rewrite h false refl = tt
... | just true  | h rewrite h true refl = no-more δ is e g
... | nothing    | h = by (e i)
  where
  by : (b : Bool) → paysC b e δ (ret (suc (size is))) (rungs is) ≤ remaining δ is
  by false = tt
  by true  = no-more δ is e g

-- The path that goes on wherever nothing is decided pays it all.
attained : (δ : Decisions) (is : List ID) → pays (go-on δ) δ (rungs is) ≡ remaining δ is
attained δ []       = refl
attained δ (i ∷ is) with decided i δ
... | just false = refl
... | just true  = attained δ is
... | nothing    = cong suc (attained δ is)

------------------------------------------------------------------------
-- 3. The same number from two positions: the places up to the first selected value, without
-- those that a decision has skipped

from-positions : (δ : Decisions) (is : List ID) → skipped-before δ is + remaining δ is ≡ stop δ is
from-positions δ []       = refl
from-positions δ (i ∷ is) with decided i δ
... | just false = refl
... | just true  = cong suc (from-positions δ is)
... | nothing    = trans (plus-suc (skipped-before δ is) (remaining δ is)) (cong suc (from-positions δ is))
  where
  plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  plus-suc zero    b = refl
  plus-suc (suc a) b = cong suc (plus-suc a b)

------------------------------------------------------------------------
-- 4. The count of open keys

-- `charged` is the price of CA22L, by which CA20F judges.
charged-is-price : (δ : Decisions) (is : List ID) → charged δ is ≡ price is δ
charged-is-price δ []       = refl
charged-is-price δ (i ∷ is) = cong (if-open (decided i δ)) (charged-is-price δ is)

-- It is too high by exactly the number of hidden keys.
overcharge : (δ : Decisions) (is : List ID) → charged δ is ≡ remaining δ is + hidden δ is
overcharge δ []       = refl
overcharge δ (i ∷ is) with decided i δ
... | just false = refl
... | just true  = overcharge δ is
... | nothing    = cong suc (overcharge δ is)

private
  counted : (δ : Decisions) (is : List ID) (i : ID) → Known-key is i → Open δ i → 1 ≤ charged δ is
  counted δ (j ∷ js) i (inl _ , refl) o rewrite o = tt
  counted δ (j ∷ js) i (inr x , p)    o with decided j δ
  ... | just _  = counted δ js i (x , p) o
  ... | nothing = tt

-- One certificate, and the count is too high.
too-high : (δ : Decisions) (is : List ID) (k i : ID) → Hides δ is k i → 1 ≤ hidden δ is
too-high δ (j ∷ js) k i (inl (refl , s , l , o)) rewrite s = counted δ js i l o
too-high δ (j ∷ js) k i (inr h) with decided j δ
... | just false = counted δ js i (later-known δ js k i h) (still-open δ js k i h)
... | just true  = too-high δ js k i h
... | nothing    = too-high δ js k i h
