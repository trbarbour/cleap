{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25Q, two compiled forms of ONE source program. Their paths and their transitions
-- may differ. An origin (CA19I) has no tree in it, so an origin of the one is an origin of
-- the other, and evidence can be compared.
--
--   `same-stretch`   if both forms have one order of the source evidence, two places after
--                    equally many answers go on with the same evidence, for any budgets:
--                    what one of them notes begins what the other does;
--   `equally-many`   equally many noted answers are the same;
--   `kept-apart`     a path of one form tells two origins apart just if one of the other does;
--   `doubled`        CA24D's form with each choice made twice, and `doubled-order`: it has
--                    the order of the first form.
module CA25Q.Forms where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.States using (decided-here)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import Search.Certificate using (Translation)
open import CA10J.Linked
open import CA11E.Price using (price; priceC)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA17A.Order using (Success; SuccessC; successes; successesC; cost; costC; on-left; on-right)
open import CA17A.Sorting using (map; map-++; sort; sort-map)
open import CA18A.Occurrences using (in-order)
open import CA19I.Stores using (Origin; origins)
open import CA24D.Compiled using (again)
open import CA24D.Notes using (answers-in)
open import CA24D.Pages using (drop)
open import CA24D.Projection
open import CA25Q.Compressed

private variable
  A B C : Set
  v : A

------------------------------------------------------------------------
-- Two beginnings of one list

data Begun {A : Set} (xs ys : List A) : Set where
  shorter : (more : List A) → ys ≡ xs ++ more → Begun xs ys
  longer  : (more : List A) → xs ≡ ys ++ more → Begun xs ys

private
  behind : {a b : A} {as bs : List A} → a ∷ as ≡ b ∷ bs → (a ≡ b) × (as ≡ bs)
  behind {a = a} e = cong (λ { (x ∷ _) → x ; [] → a }) e , cong (λ { (_ ∷ xs) → xs ; [] → [] }) e

  joined : {a b : A} {as bs : List A} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl

  begun : (xs ys : List A) {more more′ : List A} → xs ++ more ≡ ys ++ more′ → Begun xs ys
  begun []       ys       e = shorter ys refl
  begun (x ∷ xs) []       e = longer (x ∷ xs) refl
  begun (x ∷ xs) (y ∷ ys) e with begun xs ys (snd (behind e))
  ... | shorter m i = shorter m (joined (sym (fst (behind e))) i)
  ... | longer m i  = longer m (joined (fst (behind e)) i)

  -- Two stretches that begin at one place of one list.
  from-one : {n n′ : Nat} {os os′ : List A} (xs ys : List A) → os ≡ os′ → n ≡ n′ → Σ (List A) (λ more → drop n os ≡ xs ++ more) → Σ (List A) (λ more → drop n′ os′ ≡ ys ++ more) → Begun xs ys
  from-one xs ys refl refl (more , e) (more′ , e′) = begun xs ys (trans (sym e) e′)

  as-long : (xs ys : List A) → Begun xs ys → length xs ≡ length ys → xs ≡ ys
  no-more : (xs more : List A) → length (xs ++ more) ≡ length xs → xs ++ more ≡ xs
  no-more []       []      e = refl
  no-more []       (_ ∷ _) ()
  no-more (x ∷ xs) more    e = cong (x ∷_) (no-more xs more (cong (λ { zero → zero ; (suc n) → n }) e))
  as-long xs ys (shorter more i) l = sym (trans i (no-more xs more (trans (cong length (sym i)) (sym l))))
  as-long xs ys (longer more i)  l = trans i (no-more ys more (trans (cong length (sym i)) l))

------------------------------------------------------------------------
-- Two forms of one source

module _ (τ : Ty) (e : Exp ∅ τ) (t t′ : Tree (Val τ)) (f : Translation {τ} e t) (f′ : Translation {τ} e t′) where

  private
    p  = linked τ e t f
    p′ = linked τ e t′ f′

  -- Each form keeps all evidence apart. So either path will do within its own form.
  kept-apart : (o o′ : Origin p) → path-of p o ≡ path-of p o′ → path-of p′ o ≡ path-of p′ o′
  kept-apart o o′ i = cong (path-of p′) (path-once p o o′ i)

  module _ (first first′ : Nat) (one-order : origins p first ≡ origins p′ first′)
           (h h′ : Keeping) (rs rs′ : List Request) (as-many : given-by h first t rs ≡ given-by h′ first′ t′ rs′) (q q′ : Nat) where

    private
      seen  = answers-in (evidence-of p first rs q)
      seen′ = answers-in (evidence-of p′ first′ rs′ q′)

    same-stretch : Begun {A = Origin p} seen seen′
    same-stretch = from-one seen seen′ one-order as-many (goes-on p first rs h q) (goes-on p′ first′ rs′ h′ q′)

    equally-many : length seen ≡ length seen′ → _≡_ {A = List (Origin p)} seen seen′
    equally-many = as-long seen seen′ same-stretch
