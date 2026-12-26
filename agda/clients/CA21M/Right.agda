{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21M: a page of the client is the page of CA11H's outcome, and the status beside it
-- is that of the whole outcome, for every page, target, bounds, budget and fuel.
module CA21M.Right where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime using (ID; Decisions; decided; Status; Outcome; outcome; answers; status; search; searchC; join; Tree; ret; choice; fail)
open import CA11H.Workload using (tied; tree) renaming (result to outcome-of)
open import CA15E.Prune
open import Kics.Types using (pairᴸ; observePair)
open import CA18B.Hints using (size; items)
open import CA18B.Payment using (payment; ones; twos; numbers; keys-of)
open import CA18B.Syntax using (Guard)
open import CA19G.Tools using (find-all; Result; result; as-outcome; joined; Tools; tools; module Walk; module Hints)
open import CA19G.Payment using (asked; asked-right)
open import CA19H.Rule using (rule)
open import CA19H.Right using (rule-right)
open import Meaning.Demand using (Ctx)
open import CA21M.Client

private
  then-same : {A : Set} (xs ys : List A) → (xs then ys) ≡ (xs ++ ys)
  then-same []       ys = refl
  then-same (x ∷ xs) ys = cong (x ∷_) (then-same xs ys)

  found-in : {A : Set} → Result A → List A
  found-in r = answers (as-outcome r)

  both-lists : {A : Set} (r q : Result A) {xs ys : List A} → xs ≡ found-in r → ys ≡ found-in q → (xs then ys) ≡ found-in (joined r q)
  both-lists (result xs _) (result ys _) refl refl = then-same xs ys

module _ {Γ : Ctx} {ks : List ID} (T : Tools Γ ks) (k : Nat) {A : Set} where

  open Lazily T k {A}
  open Walk T k {A}

  -- Whatever the tools are, the list is that of CA19G's walk.
  list-same  : (m : Nat) (δ : Decisions) (s : Known (size ks)) (h : Hinted (size ks) A) → list m δ s h ≡ found-in (walk m δ s h)
  listC-same : (d : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known (size ks)) (i : ID) (l r : Hinted (size ks) A) → listC d m δ s i l r ≡ found-in (walkC d m δ s i l r)
  listE-same : (c : Checked (size ks)) (m : Nat) (δ : Decisions) (h : Hinted (size ks) A) → listE c m δ h ≡ found-in (walkE c m δ h)
  list-same m δ s (ret v)        = refl
  list-same m δ s (choice i l r) = listC-same (decided i δ) m δ s i l r
  list-same m δ s fail           = refl
  list-same m δ s (under cs h)   = listE-same (check (size ks) k s cs) m δ h
  listC-same (just false) m       δ s i l r = list-same m δ s l
  listC-same (just true)  m       δ s i l r = list-same m δ s r
  listC-same nothing      zero    δ s i l r = refl
  listC-same nothing      (suc m) δ s i l r = both-lists (walkE (learnt false) m ((i , false) ∷ δ) l) (walkE (learnt true) m ((i , true) ∷ δ) r)
    (listE-same (learnt false) m ((i , false) ∷ δ) l) (listE-same (learnt true) m ((i , true) ∷ δ) r)
    where
    learnt : Bool → Checked (size ks)
    learnt b = check (size ks) k s (find-all T i b)
  listE-same refuted     m δ h = refl
  listE-same (open-as s) m δ h = list-same m δ s h

payments-right : (t b c k m : Nat) → payments t b c k m ≡ answers (outcome-of tied t b c m)
payments-right t b c k m = trans (list-same T k m [] (nothing-known (size ks)) h) (cong answers (asked-right true false t b c k m))
  where
  ks = keys-of b c
  T : Tools (Guard.scope payment) ks
  T = tools true false (numbers t b c) ks
  h = Hints.itemsᵀ T (numbers t b c) (observePair (pairᴸ (ones b) (twos c))) (just t) (items (Guard.sum payment))

at-once-same : (t b c k m : Nat) → at-once t b c k m ≡ payments t b c k m
at-once-same t b c k m = trans (of-same (asked true false t b c k m)) (trans (cong answers (asked-right true false t b c k m)) (sym (payments-right t b c k m)))
  where
  of-same : (r : Result (Nat × Nat)) → listed-in r ≡ answers (as-outcome r)
  of-same (result _ _) = refl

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

unpruned-right : (t b c m : Nat) → unpruned t b c m ≡ answers (outcome-of tied t b c m)
unpruned-right t b c m = plain-same m [] (tree tied t b c)

-- What the reference would say of the same page
paged : (i n : Nat) → Outcome (Nat × Nat) → Reply
paged i n (outcome xs s) = reply (page i n xs) s

some-right : (i n t b c k m : Nat) → some i n t b c k m ≡ paged i n (outcome-of tied t b c m)
some-right i n t b c k m = by (outcome-of tied t b c m) (payments-right t b c k m) (rule-right t b c m)
  where
  by : (o : Outcome (Nat × Nat)) {xs : List (Nat × Nat)} {s : Status} → xs ≡ answers o → s ≡ status o → reply (page i n xs) s ≡ paged i n o
  by (outcome _ _) refl refl = refl

-- The strict consumer says the same. Only what it forces is different.
strictly-same : (i n t b c k m : Nat) → strictly i n t b c k m ≡ some i n t b c k m
strictly-same i n t b c k m = cong (λ ys → reply ys (rule b c m)) (end-same (payments t b c k m) _)
  where
  end-same : {A B : Set} (xs : List A) (b : B) → to-the-end xs b ≡ b
  end-same []       b = refl
  end-same (_ ∷ xs) b = end-same xs b

------------------------------------------------------------------------
-- Pages, for any list

private
  take-none : {A : Set} (n : Nat) → take {A} n [] ≡ []
  take-none zero    = refl
  take-none (suc n) = refl

-- Two pages that follow one another are one page. So reading page by page loses nothing.
next-page : {A : Set} (n n′ : Nat) (xs : List A) → (page 0 n xs then page n n′ xs) ≡ page 0 (n + n′) xs
next-page zero    n′ xs       = refl
next-page (suc n) n′ []       = take-none n′
next-page (suc n) n′ (x ∷ xs) = cong (x ∷_) (next-page n n′ xs)
