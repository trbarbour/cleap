{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13I: which part of the earlier decisions a search depends on. `keys t` lists
-- every key in the tree, on both sides of each choice. Two lists of decisions that
-- answer alike on those keys give the same search, whatever else they hold.
module CA13I.Keys where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10D.Agreement using (newest; decided-newest)
open import CA10E.Fuel using (stable)

private variable
  A : Set

------------------------------------------------------------------------
-- The keys, and agreement on them. Nothing is said of the lists themselves.

keys : Tree A → List ID
keys (ret _)        = []
keys (choice i l r) = i ∷ keys l ++ keys r
keys fail           = []

Agree : List ID → Decisions → Decisions → Set
Agree []       δ ε = ⊤
Agree (i ∷ ks) δ ε = (decided i δ ≡ decided i ε) × Agree ks δ ε

agree-left : (ks js : List ID) {δ ε : Decisions} → Agree (ks ++ js) δ ε → Agree ks δ ε
agree-left []       js a       = tt
agree-left (k ∷ ks) js (e , a) = e , agree-left ks js a

agree-right : (ks js : List ID) {δ ε : Decisions} → Agree (ks ++ js) δ ε → Agree js δ ε
agree-right []       js a       = a
agree-right (k ∷ ks) js (e , a) = agree-right ks js a

agree-refl : (ks : List ID) (δ : Decisions) → Agree ks δ δ
agree-refl []       δ = tt
agree-refl (k ∷ ks) δ = refl , agree-refl ks δ

-- One more decision on both sides, the same: that key now answers alike, and the others did before.
both-extended : (ks : List ID) (i : ID) (b : Bool) {δ ε : Decisions} → Agree ks δ ε → Agree ks ((i , b) ∷ δ) ((i , b) ∷ ε)
both-extended []       i b a       = tt
both-extended (j ∷ ks) i b {δ} {ε} (e , a) =
  trans (decided-newest i b δ j) (trans (cong (newest (sameID j i) b) e) (sym (decided-newest i b ε j))) , both-extended ks i b a

------------------------------------------------------------------------
-- The search

same-search  : (n : Nat) (t : Tree A) {δ ε : Decisions} → Agree (keys t) δ ε → search n δ t ≡ search n ε t
same-searchC : (d : Maybe Bool) (n : Nat) (i : ID) (l r : Tree A) {δ ε : Decisions} → Agree (keys l ++ keys r) δ ε
             → searchC d n δ i l r ≡ searchC d n ε i l r
same-search n (ret _)        a       = refl
same-search n (choice i l r) {δ} {ε} (e , a) =
  trans (same-searchC (decided i δ) n i l r a) (cong (λ d → searchC d n ε i l r) e)
same-search n fail           a       = refl
same-searchC (just false) n       i l r a = same-search n l (agree-left (keys l) (keys r) a)
same-searchC (just true)  n       i l r a = same-search n r (agree-right (keys l) (keys r) a)
same-searchC nothing      zero    i l r a = refl
same-searchC nothing      (suc n) i l r a = joined
  (same-search n l (both-extended (keys l) i false (agree-left (keys l) (keys r) a)))
  (same-search n r (both-extended (keys r) i true (agree-right (keys l) (keys r) a)))
  where
  joined : {o o′ p p′ : Outcome _} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

-- A result that was exhausted serves every larger fuel too. A cut one serves its own fuel only.
reusable : (n m : Nat) (t : Tree A) {δ ε : Decisions} → n ≤ m → Exhausted (status (search n δ t)) → Agree (keys t) δ ε
         → search n δ t ≡ search m ε t
reusable n m t {δ} p e a = trans (stable δ t n m p e) (same-search m t a)

------------------------------------------------------------------------
-- A list that covers the keys of a tree does as well

Covers : List ID → Tree A → Set
Covers ks t = {δ ε : Decisions} → Agree ks δ ε → Agree (keys t) δ ε

-- What a store answers on some keys, as data that can be compared
view : List ID → Decisions → List (Maybe Bool)
view []       δ = []
view (k ∷ ks) δ = decided k δ ∷ view ks δ

private
  front : Maybe Bool → List (Maybe Bool) → Maybe Bool
  front m []      = m
  front _ (x ∷ _) = x
  rest : List (Maybe Bool) → List (Maybe Bool)
  rest []       = []
  rest (_ ∷ xs) = xs

same-view : (ks : List ID) {δ ε : Decisions} → view ks δ ≡ view ks ε → Agree ks δ ε
same-view []       e = tt
same-view (k ∷ ks) e = cong (front nothing) e , same-view ks (cong rest e)

view-same : (ks : List ID) {δ ε : Decisions} → Agree ks δ ε → view ks δ ≡ view ks ε
view-same []       a       = refl
view-same (k ∷ ks) (e , a) = cons e (view-same ks a)
  where
  cons : {x y : Maybe Bool} {xs ys : List (Maybe Bool)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  cons refl refl = refl

------------------------------------------------------------------------
-- The keys without repetition

known : ID → List ID → Bool
known i []       = false
known i (k ∷ ks) = sameID i k || known i ks

insert : ID → List ID → List ID
insertB : Bool → ID → List ID → List ID
insert i ks = insertB (known i ks) i ks
insertB true  i ks = ks
insertB false i ks = i ∷ ks

merge : List ID → List ID → List ID
merge []       js = js
merge (k ∷ ks) js = insert k (merge ks js)

private
  same→equal : (i j : ID) → sameID i j ≡ true → i ≡ j
  same→equal []          []          e = refl
  same→equal []          (_ ∷ j)     ()
  same→equal (false ∷ i) []          ()
  same→equal (true ∷ i)  []          ()
  same→equal (false ∷ i) (false ∷ j) e = cong (false ∷_) (same→equal i j e)
  same→equal (false ∷ i) (true ∷ j)  ()
  same→equal (true ∷ i)  (false ∷ j) ()
  same→equal (true ∷ i)  (true ∷ j)  e = cong (true ∷_) (same→equal i j e)

  known-agrees : (i : ID) (ks : List ID) {δ ε : Decisions} → known i ks ≡ true → Agree ks δ ε → decided i δ ≡ decided i ε
  known-agrees i (k ∷ ks) {δ} {ε} e (a , as) = go (sameID i k) refl e
    where
    go : (b : Bool) → sameID i k ≡ b → (b || known i ks) ≡ true → decided i δ ≡ decided i ε
    go true  s e = subst (λ j → decided j δ ≡ decided j ε) (sym (same→equal i k s)) a
    go false s e = known-agrees i ks e as

insert-covers : (i : ID) (ks : List ID) {δ ε : Decisions} → Agree (insert i ks) δ ε → (decided i δ ≡ decided i ε) × Agree ks δ ε
insert-covers i ks {δ} {ε} = go (known i ks) refl
  where
  go : (b : Bool) → known i ks ≡ b → Agree (insertB b i ks) δ ε → (decided i δ ≡ decided i ε) × Agree ks δ ε
  go true  e a = known-agrees i ks e a , a
  go false e a = a

merge-covers : (ks js : List ID) {δ ε : Decisions} → Agree (merge ks js) δ ε → Agree ks δ ε × Agree js δ ε
merge-covers []       js a = tt , a
merge-covers (k ∷ ks) js a = let e , b = insert-covers k (merge ks js) a ; c , d = merge-covers ks js b in (e , c) , d

agree-++ : (ks js : List ID) {δ ε : Decisions} → Agree ks δ ε → Agree js δ ε → Agree (ks ++ js) δ ε
agree-++ []       js a       b = b
agree-++ (k ∷ ks) js (e , a) b = e , agree-++ ks js a b

covers-choice : (i : ID) (ks js : List ID) (l r : Tree A) → Covers ks l → Covers js r → Covers (insert i (merge ks js)) (choice i l r)
covers-choice i ks js l r c d a =
  let e , b = insert-covers i (merge ks js) a ; x , y = merge-covers ks js b in e , agree-++ (keys l) (keys r) (c x) (d y)
