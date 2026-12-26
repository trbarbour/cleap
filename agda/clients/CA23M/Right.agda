{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M: the arithmetic client is the search of the generated query, and so it has the
-- certificate of the generated source. All of this holds for every target, both bounds and
-- every fuel. So no fallback is needed below the price.
module CA23M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; to; from; to-from)
open import Kics.Runtime
open import Meaning.Demand using (nat; _⊗_; _yields_)
open import Search.Certificate using (Certificate; translation; soundness; distinct)
open import CA18B.Fee using (tree-of)
open import CA19G.Tools using (Result; result; as-outcome)
open import CA19H.Rule using (rule)
open import CA20M.Client using (with-fee)
open import CA20M.Right using (fee-right; fee-status)
open import CA21O.Source using (source-of; certified) renaming (result to outcome-of)
open import CA21O.Closed using (expected; closed)
open import CA21O.Exact using (paying; found; Pays; once; all-there) renaming (pays to pays-at)
open import CA23M.Direct
open import CA23M.Order using (in-order)
open import CA23M.Client

------------------------------------------------------------------------
-- The whole outcome: the payments, how often and in which order, and the status

payments-right : (t b c m : Nat) → payments t b c m ≡ answers (outcome-of t b c m)
payments-right t b c m = trans (in-order t b c m) (cong answers (sym (closed t b c m)))

direct-right : (t b c m : Nat) → direct t b c m ≡ outcome-of t b c m
direct-right t b c m = whole (outcome-of t b c m) (payments-right t b c m) (sym (fee-status t b c m))
  where
  whole : (o : Outcome (Nat × Nat)) {xs : List (Nat × Nat)} {s : Status} → xs ≡ answers o → s ≡ status o → outcome xs s ≡ o
  whole (outcome _ _) refl refl = refl

direct-certified : (t b c m : Nat) → Certificate {nat ⊗ nat} (source-of t b c) (tree-of t b c) m (direct t b c m)
direct-certified t b c m = subst (Certificate {nat ⊗ nat} (source-of t b c) (tree-of t b c) m) (sym (direct-right t b c m)) (certified t b c m)

-- With enough fuel it is CA21O's enumeration, which goes through all pairs within the bounds.
complete-list : (t b c m : Nat) → (b + c) ≤ m → payments t b c m ≡ paying t b c
complete-list t b c m e = trans (payments-right t b c m) (cong answers (found t b c m e))

------------------------------------------------------------------------
-- What stands in the list. This says nothing about the order.

pays : (t b c m x y : Nat) → (x , y) ∈ payments t b c m → Pays t b c x y
pays t b c m x y p = pays-at t b c m x y (subst ((x , y) ∈_) (payments-right t b c m) p)

all-paid : (t b c m x y : Nat) → Exhausted (rule b c m) → Pays t b c x y → (x , y) ∈ payments t b c m
all-paid t b c m x y e p = subst ((x , y) ∈_) (sym (payments-right t b c m)) (all-there t b c m x y (subst Exhausted (sym (fee-status t b c m)) e) p)

-- No payment stands there twice, at any fuel.
one-place : (t b c m x y : Nat) (i j : (x , y) ∈ payments t b c m) → i ≡ j
one-place t b c m x y i j = distinct h i j (trans (sym (back (soundness h i))) (trans (cong (to (translation h (x , y))) (once t b c x y _ _)) (back (soundness h j))))
  where
  h = direct-certified t b c m
  back : (d : Derivation [] (tree-of t b c) (x , y)) → to (translation h (x , y)) (from (translation h (x , y)) d) ≡ d
  back = to-from (translation h (x , y))

------------------------------------------------------------------------
-- The pages of the three clients are the same.

private
  then-same : {A : Set} (xs ys : List A) → (xs then ys) ≡ (xs ++ ys)
  then-same []       ys = refl
  then-same (x ∷ xs) ys = cong (x ∷_) (then-same xs ys)

plain-same  : {A : Set} (m : Nat) (δ : Decisions) (h : Tree A) → plain m δ h ≡ answers (search m δ h)
plainC-same : {A : Set} (d : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → plainC d m δ i l r ≡ answers (searchC d m δ i l r)
plain-same m δ (ret v)        = refl
plain-same m δ (choice i l r) = plainC-same (decided i δ) m δ i l r
plain-same m δ fail           = refl
plainC-same (just false) m       δ i l r = plain-same m δ l
plainC-same (just true)  m       δ i l r = plain-same m δ r
plainC-same nothing      zero    δ i l r = refl
plainC-same nothing      (suc m) δ i l r = by (search m _ l) (search m _ r) (plain-same m ((i , false) ∷ δ) l) (plain-same m ((i , true) ∷ δ) r)
  where
  by : {A : Set} (o q : Outcome A) {xs ys : List A} → xs ≡ answers o → ys ≡ answers q → (xs then ys) ≡ answers (join o q)
  by (outcome xs _) (outcome ys _) refl refl = then-same xs ys

searched-same : (i n t b c m : Nat) → searched i n t b c m ≡ by-arithmetic i n t b c m
searched-same i n t b c m = cong (λ xs → reply (page i n xs) (rule b c m)) (trans (plain-same m [] (tree-of t b c)) (sym (payments-right t b c m)))

pruned-same : (i n t b c k m : Nat) → pruned i n t b c k m ≡ by-arithmetic i n t b c m
pruned-same i n t b c k m = trans (of-same (with-fee t b c k m)) (cong of-outcome (trans (fee-right t b c k m) (sym (direct-right t b c m))))
  where
  of-outcome : Outcome (Nat × Nat) → Reply
  of-outcome (outcome xs s) = reply (page i n xs) s
  of-same : (r : Result (Nat × Nat)) → page-of i n r ≡ of-outcome (as-outcome r)
  of-same (result _ _) = refl
