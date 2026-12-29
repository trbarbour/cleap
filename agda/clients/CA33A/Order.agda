{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A, what the link leaves out. The relation between a source term and a tree is one
-- statement for each VALUE. So it has multiplicity, and neither the order of the answers nor
-- the names of the choices. CA32A has the order.
module CA33A.Order where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Correct using (closed-correct)
open import Link.Statement using (flip≅; SameBag)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_; nat; _⊗_)
open import Search.Certificate
open import CA31A.Stock using (ask; ask-joined; joinedᴸ; heavyᴸ)
open import CA31A.Same using (guide)
open import CA32A.Loops using (filled-in; verdict; _fits_)
open import CA32A.Exact using (every-fuel)
open import CA33A.Linked
open import CA33A.Meaning

------------------------------------------------------------------------
-- 1. What the relation gives: two ended searches that are linked to one source have the same
-- answers, each as often. This is for any trees, whoever wrote them.

same-answers : {τ : Ty} {e : Exp ∅ τ} {t t′ : Tree (Val τ)} (m n : Nat) → Translation {τ} e t → Translation {τ} e t′
             → Exhausted (status (search m [] t)) → Exhausted (status (search n [] t′)) → SameBag (answers (search m [] t)) (answers (search n [] t′))
same-answers {τ} {e} {t} {t′} m n l l′ x x′ v = complete (certificate {τ} {e} t l m) x ∘≅ flip≅ (complete (certificate {τ} {e} t′ l′ n) x′)

------------------------------------------------------------------------
-- 2. What it doesn't give. A tree written by hand that is linked to the guide's call with 4, 4
-- and 2 too, and has the two answers in the other order.

backwards : Tree (Nat × Nat)
backwards = choice [] (ret (0 , 1)) (ret (4 , 0))

private
  the-guide's : (v : Nat × Nat) → _yields_ {nat ⊗ nat} (source-of 4 4 2) v ≅ v ∈ ((4 , 0) ∷ (0 , 1) ∷ [])
  the-guide's v = flip≅ (complete (certified 4 4 2 6) tt)

  turned : {A B : Set} → (A ⊎ (B ⊎ ⊥)) ≅ (B ⊎ A)
  turned = iso (λ { (inl a) → inr a ; (inr (inl b)) → inl b }) (λ { (inl b) → inr (inl b) ; (inr a) → inl a })
    (λ { (inl a) → refl ; (inr (inl b)) → refl }) (λ { (inl b) → refl ; (inr a) → refl })

backwards-is-linked : Translation {nat ⊗ nat} (source-of 4 4 2) backwards
backwards-is-linked v = the-guide's v ∘≅ turned

two-orders : (ask joinedᴸ 4 4 2 6 ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted) × (search 1 [] backwards ≡ outcome ((0 , 1) ∷ (4 , 0) ∷ []) exhausted)
two-orders = refl , refl

-- So no function of the source alone tells the list of every linked search.
no-order : (f : Exp ∅ (nat ⊗ nat) → List (Nat × Nat))
         → ((e : Exp ∅ (nat ⊗ nat)) (t : Tree (Nat × Nat)) (n : Nat) → Translation {nat ⊗ nat} e t → Exhausted (status (search n [] t)) → answers (search n [] t) ≡ f e) → ⊥
no-order f h = differ (h (source-of 4 4 2) (guide joinedᴸ 4 4 2) 6 (translation-of 4 4 2) tt) (h (source-of 4 4 2) backwards 1 backwards-is-linked tt)
  where
  first second : List (Nat × Nat)
  first  = (4 , 0) ∷ (0 , 1) ∷ []
  second = (0 , 1) ∷ (4 , 0) ∷ []
  differ : {xs : List (Nat × Nat)} → first ≡ xs → second ≡ xs → ⊥
  differ refl ()

-- The order comes from the search of this tree, and there CA32A knows the whole list. Together:
-- the list, and that each entry is a way in which the declaration yields it.
ordered-and-linked : (k t b c fuel : Nat)
  → (ask-joined k t b c fuel ≡ outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel)))
  × ((x y : Nat) → (x , y) ∈ answers (ask-joined k t b c fuel) → Yields t b c x y)
ordered-and-linked k t b c fuel = every-fuel k t b c fuel , λ x y m → fst (to (certified-shows≅ t b c fuel x y k) m)

------------------------------------------------------------------------
-- 3. The link holds at every supply. The names of the choices depend on the supply, and so does
-- a decision made before the search.

at-any-supply : (t b c : Nat) (s : Supply) → Translation {nat ⊗ nat} (source-of t b c) (observePair (program t b c s))
at-any-supply t b c s = closed-correct (λ _ → program t b c s) (translated t b c s)

-- "Not four short pieces", by the name that the first question has at the guide's supply
not-four : Decisions
not-four = (left (left (left [])) , true) ∷ []

elsewhere : Tree (Nat × Nat)
elsewhere = observePair (program 4 4 2 (right []))

supply-matters : (search 6 not-four (guide joinedᴸ 4 4 2) ≡ outcome ((0 , 1) ∷ []) exhausted)
               × (search 6 not-four elsewhere ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted)
               × (search 6 [] elsewhere ≡ ask joinedᴸ 4 4 2 6)
supply-matters = refl , refl , refl

------------------------------------------------------------------------
-- 4. A changed connector isn't linked to `joined`. One long piece fills a run of
-- four in `joined` and not in `heavy`.

other-connector : Translation {nat ⊗ nat} (source-of 4 0 1) (guide heavyᴸ 4 0 1) → ⊥
other-connector l = from (exact {v = 0 , 1} 1 [] (guide heavyᴸ 4 0 1) tt) (to (l (0 , 1)) (from (joined-yields 4 0 1 0 1) (tt , tt , refl)))

-- Without long pieces the mistake doesn't show: the two trees are equal, and both are linked.
without-long-pieces : Translation {nat ⊗ nat} (source-of 4 4 0) (guide heavyᴸ 4 4 0)
without-long-pieces = subst (Translation {nat ⊗ nat} (source-of 4 4 0)) same-tree (translation-of 4 4 0)
  where
  same-tree : guide joinedᴸ 4 4 0 ≡ guide heavyᴸ 4 4 0
  same-tree = refl
