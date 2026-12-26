{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P: what the fee client says about the generated source term. The client's reply
-- is a page of the outcome that CA21O certified, so the certificate, the arithmetic of the
-- fee, the order and the status hold of the reply itself. No search is left in the
-- statements at the end.
module CA22P.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; to; from)
open import Kics.Runtime hiding (run; some)
open import Kics.Types using (pairᴸ; observePair)
open import Meaning.Demand using (nat; _⊗_; _yields_)
open import Search.Certificate using (Certificate; source)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_; tested; Means)
open import CA13D.Draws using (ended)
open import CA15E.Prune using (nothing-known)
open import CA18B.Syntax using (Guard; Sum)
open import CA18B.Hints using (size; items)
open import CA18B.Payment using (ones; twos; keys-of)
open import CA18B.Fee using (fee; numbers; tree-of)
open import CA19G.Tools using (result; as-outcome; Tools; tools; module Hints)
open import CA19H.Rule using (rule)
open import CA20M.Asked using (asks-both)
open import CA20M.Client using (Pay; Scope; roles; settled) renaming (with-fee to all-with-fee)
open import CA20M.Right using (reference; settled-right; status-right; fee-right; fee-status)
open import CA21M.Client using (page; drop; take; Reply; reply; to-the-end)
open import CA21M.Right using (list-same; plain-same; paged)
open import CA21O.Source using (source-of; certified) renaming (result to outcome-of)
open import CA21O.Closed using (expected; closed)
open import CA21O.Exact using (paying; Pays; found; pays; all-there; too-high; fee-yields)
open import CA22P.Client

listing : Reply → List (Nat × Nat)
listing (reply xs _) = xs

ending : Reply → Status
ending (reply _ s) = s

------------------------------------------------------------------------
-- The client's page is the reference's, for every guard that is a sum

payments-right : (g : Sum Scope) (t b c k m : Nat) → payments g t b c k m ≡ answers (reference g t b c m)
payments-right g t b c k m = trans (list-same T k m [] (nothing-known (size ks)) h) (cong answers (settled-right g t b c k m))
  where
  ks = keys-of b c
  T : Tools Scope ks
  T = tools true false (numbers t b c) ks
  h = Hints.itemsᵀ T (numbers t b c) (observePair (pairᴸ (ones b) (twos c))) (just t) (items g)

some-right : (g : Sum Scope) (i n t b c k m : Nat) → some g i n t b c k m ≡ paged i n (reference g t b c m)
some-right g i n t b c k m = by (asks-both roles g) refl
  where
  direct : (o : Outcome (Nat × Nat)) {xs : List (Nat × Nat)} {s : Status} → xs ≡ answers o → s ≡ status o → reply (page i n xs) s ≡ paged i n o
  direct (outcome _ _) refl refl = refl
  walked : (r : Pay) {o : Outcome (Nat × Nat)} → as-outcome r ≡ o → page-of i n r ≡ paged i n o
  walked (result _ _) refl = refl
  by : (q : Bool) → asks-both roles g ≡ q → answered q g i n t b c k m ≡ paged i n (reference g t b c m)
  by true  h = direct (reference g t b c m) (payments-right g t b c k m) (sym (status-right g h t b c m))
  by false h = walked (settled g t b c k m) (settled-right g t b c k m)

------------------------------------------------------------------------
-- CA20M's client, which returns everything, has the certificate of the generated source.

all-right : (t b c k m : Nat) → as-outcome (all-with-fee t b c k m) ≡ outcome-of t b c m
all-right = fee-right

client-certified : (t b c k m : Nat) → Certificate {nat ⊗ nat} (source-of t b c) (tree-of t b c) m (as-outcome (all-with-fee t b c k m))
client-certified t b c k m = subst (Certificate {nat ⊗ nat} (source-of t b c) (tree-of t b c) m) (sym (all-right t b c k m)) (certified t b c m)

------------------------------------------------------------------------
-- A page, for every target, bounds, budget and FUEL

with-fee-right : (i n t b c k m : Nat) → with-fee i n t b c k m ≡ paged i n (outcome-of t b c m)
with-fee-right = some-right (Guard.sum fee)

-- CA21O's formula, which has no tree
at-every-fuel : (i n t b c k m : Nat) → with-fee i n t b c k m ≡ paged i n (expected t b c m)
at-every-fuel i n t b c k m = trans (with-fee-right i n t b c k m) (cong (paged i n) (closed t b c m))

-- The status is about the whole search, and it depends on nothing but the price.
status-is : (i n t b c k m : Nat) → ending (with-fee i n t b c k m) ≡ rule b c m
status-is i n t b c k m = refl

private
  finished : (a m : Nat) (d : Bool) → Means a m d → (Exhausted (ended d) → a ≤ m) × (a ≤ m → Exhausted (ended d))
  finished a m true  p = (λ _ → p) , λ _ → tt
  finished a m false p = (λ ()) , λ q → never m (≤-trans (suc m) a m p q)
    where
    never : (m : Nat) → suc m ≤ m → ⊥
    never (suc m) p = never m p

-- Complete exactly if the fuel pays for both draws. There is no hypothesis on the target.
exactly-paid : (i n t b c k m : Nat) → (Exhausted (ending (with-fee i n t b c k m)) → (b + c) ≤ m) × ((b + c) ≤ m → Exhausted (ending (with-fee i n t b c k m)))
exactly-paid i n t b c k m = finished (b + c) m ((b + c) ≤ᵇ m) (tested (b + c) m)

------------------------------------------------------------------------
-- What stands on a page

private
  ∈-drop : {A : Set} {v : A} (i : Nat) (xs : List A) → v ∈ drop i xs → v ∈ xs
  ∈-drop zero    xs       m = m
  ∈-drop (suc i) (x ∷ xs) m = inr (∈-drop i xs m)

  ∈-take : {A : Set} {v : A} (n : Nat) (xs : List A) → v ∈ take n xs → v ∈ xs
  ∈-take (suc n) (x ∷ xs) (inl e) = inl e
  ∈-take (suc n) (x ∷ xs) (inr m) = inr (∈-take n xs m)

  ∈-page : {A : Set} {v : A} (i n : Nat) (xs : List A) → v ∈ page i n xs → v ∈ xs
  ∈-page i n xs m = ∈-drop i xs (∈-take n (drop i xs) m)

  on-page : (i n t b c k m : Nat) {v : Nat × Nat} → v ∈ listing (with-fee i n t b c k m) → v ∈ answers (outcome-of t b c m)
  on-page i n t b c k m {v} p = subst (v ∈_) (payments-right (Guard.sum fee) t b c k m) (∈-page i n (payments (Guard.sum fee) t b c k m) p)

-- At any fuel, everything on a page is an answer of the source, and pays the target with the fee.
page-source : (i n t b c k m x y : Nat) → (x , y) ∈ listing (with-fee i n t b c k m) → _yields_ {nat ⊗ nat} (source-of t b c) (x , y)
page-source i n t b c k m x y p = source (certified t b c m) (on-page i n t b c k m p)

page-pays : (i n t b c k m x y : Nat) → (x , y) ∈ listing (with-fee i n t b c k m) → Pays t b c x y
page-pays i n t b c k m x y p = pays t b c m x y (on-page i n t b c k m p)

-- More than every coin and the fee can't be paid. So the page is empty at every fuel. The
-- status is still the rule's.
above : (i n t b c k m : Nat) → suc ((c + suc c) + b) ≤ t → with-fee i n t b c k m ≡ reply [] (rule b c m)
above i n t b c k m e = cong (λ xs → reply xs (rule b c m)) (empty _ λ { {x , y} p → too-high t b c x y e (page-source i n t b c k m x y p) })
  where
  empty : {A : Set} (xs : List A) → ({v : A} → v ∈ xs → ⊥) → xs ≡ []
  empty []       h = refl
  empty (x ∷ xs) h = no (h (inl refl))
    where
    no : ⊥ → (x ∷ xs) ≡ []
    no ()

------------------------------------------------------------------------
-- With enough fuel

-- The page of CA21O's ordered list: the most twos first, then the most ones.
in-order : (i n t b c k m : Nat) → (b + c) ≤ m → with-fee i n t b c k m ≡ reply (page i n (paying t b c)) exhausted
in-order i n t b c k m e = trans (with-fee-right i n t b c k m) (cong (paged i n) (found t b c m e))

-- If the client says that nothing is missing, then every way to pay is among all payments.
nothing-missing : (t b c k m x y : Nat) → Exhausted (rule b c m) → Pays t b c x y → (x , y) ∈ payments (Guard.sum fee) t b c k m
nothing-missing t b c k m x y e p = subst ((x , y) ∈_) (sym (payments-right (Guard.sum fee) t b c k m))
  (all-there t b c m x y (subst Exhausted (sym (fee-status t b c m)) e) p)

------------------------------------------------------------------------
-- The control and the plain search have the same value.

strictly-same : (i n t b c k m : Nat) → strictly i n t b c k m ≡ with-fee i n t b c k m
strictly-same i n t b c k m = cong (λ ys → reply ys (rule b c m)) (end-same (payments (Guard.sum fee) t b c k m) _)
  where
  end-same : {A B : Set} (xs : List A) (b : B) → to-the-end xs b ≡ b
  end-same []       b = refl
  end-same (_ ∷ xs) b = end-same xs b

-- So everything above holds of the plain search's page as well.
plainly-same : (i n t b c k m : Nat) → plainly i n t b c m ≡ with-fee i n t b c k m
plainly-same i n t b c k m = cong (λ xs → reply (page i n xs) (rule b c m)) (trans (plain-same m [] (tree-of t b c)) (sym (payments-right (Guard.sum fee) t b c k m)))
