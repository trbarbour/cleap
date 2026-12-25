{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19B, the full rows a caller may ask for afterwards. A path of a plan leaves the keys
-- that it never drew open. A caller that wants bits for some word of keys asks the store again,
-- with the path's own bits as decisions. The search itself never does this.
module CA19B.Table where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Order using (each-++)
open import CA14C.Project using (size)
open import CA18D.Word
open import CA18D.Order using (walk ; walkC ; walk-fitting ; consistent-models)
open import CA18D.Keyed using (by-key)
open import CA19B.Told
open import CA19B.Plan

private variable
  A B : Set

-- What is decided at the end of a path
follow : Decisions → Route → Decisions
follow δ []      = δ
follow δ (d ∷ r) = follow (d ∷ δ) r

completions : (m : Nat) → Keys m → Decisions → Route → List (Bits m)
completions m ws δ path = solved m (follow δ path) ws []

------------------------------------------------------------------------
-- Their number: a factor two for each different key of the request that the path left open

power : Nat → Nat
power zero    = 1
power (suc k) = power k + power k

private
  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

  size-map : (f : A → B) (xs : List A) → size (map f xs) ≡ size xs
  size-map f []       = refl
  size-map f (x ∷ xs) = cong suc (size-map f xs)

  plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  plus refl refl = refl

  size-rows : (n : Nat) → size (rows n) ≡ power n
  size-rows zero    = refl
  size-rows (suc n) = trans (size-++ (map (false ,_) (rows n)) _)
    (plus (trans (size-map _ (rows n)) (size-rows n)) (trans (size-map _ (rows n)) (size-rows n)))

  all-kept : (xs : List A) → select (λ _ → true) xs ≡ xs
  all-kept []       = refl
  all-kept (x ∷ xs) = cong (x ∷_) (all-kept xs)

unguarded : (n : Nat) (δ : Decisions) (ks : Keys n) → solved n δ ks [] ≡ fitting n δ ks
unguarded n δ ks = trans (solved-models n δ ks []) (cong (select (consistent n δ ks)) (all-kept (rows n)))

how-many : (m : Nat) (ws : Keys m) (δ : Decisions) (path : Route) → size (completions m ws δ path) ≡ power (need m (follow δ path) ws)
how-many m ws δ path = trans (cong size (trans (unguarded m ε ws) (sym (by-key m ε ws)))) (trans (size-map _ (rows (need m ε ws))) (size-rows (need m ε ws)))
  where ε = follow δ path

------------------------------------------------------------------------
-- The conditional draw: the completions of its paths, one path after the other, are the table
-- of both keys, in its order.

private
  Alike : Decisions → Decisions → Set
  Alike δ ε = (j : ID) → decided j δ ≡ decided j ε

  alike-more : (i : ID) (b : Bool) {δ ε : Decisions} → Alike δ ε → Alike ((i , b) ∷ δ) ((i , b) ∷ ε)
  alike-more i b e j with sameID j i
  ... | true  = refl
  ... | false = e j

  appended : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  appended refl refl = refl

  walk-alike : (n : Nat) {δ ε : Decisions} → Alike δ ε → (ks : Keys n) → walk n δ ks ≡ walk n ε ks
  walk-alike zero            e _        = refl
  walk-alike (suc n) {δ} {ε} e (i , is) = trans (cong (λ m → walkC m n δ i is) (e i)) (go (decided i ε))
    where
    go : (m : Maybe Bool) → walkC m n δ i is ≡ walkC m n ε i is
    go (just b) = cong (map (b ,_)) (walk-alike n e is)
    go nothing  = appended (cong (map (false ,_)) (walk-alike n (alike-more i false e) is)) (cong (map (true ,_)) (walk-alike n (alike-more i true e) is))

  -- To decide a key again as it was changes nothing.
  again : (i : ID) (b : Bool) (δ : Decisions) → decided i δ ≡ just b → Alike ((i , b) ∷ δ) δ
  again i b δ u j with sameID j i in e
  ... | true  = sym (trans (cong (λ k → decided k δ) (sameID-sound j i e)) u)
  ... | false = refl

  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ with sameID i i | sameID-self i
  ... | true | _ = refl

  decided-walk : (n : Nat) (i : ID) (b : Bool) (δ : Decisions) (is : Keys n) → decided i δ ≡ just b → walk (suc n) δ (i , is) ≡ map (b ,_) (walk n δ is)
  decided-walk n i b δ is u = cong (λ m → walkC m n δ i is) u

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

module _ (x y : ID) where

  -- Each path is returned as the bits that it drew.
  paths : Plan Route
  paths = conditional x y [] ((x , false) ∷ []) [] λ b → (x , true) ∷ (y , b) ∷ []

  asked : Decisions → Route → List (Bits 2)
  asked δ path = walk 2 (follow δ path) (x , y , tt)

  private
    late-tree : Tree Route
    late-tree = tree (block 1 (y , tt) [] λ ρ → (x , true) ∷ (y , fst ρ) ∷ [])

    early-part : (δ : Decisions) → decided x ((x , false) ∷ δ) ≡ just false → asked δ ((x , false) ∷ []) ++ [] ≡ map (false ,_) (walk 1 ((x , false) ∷ δ) (y , tt))
    early-part δ u = trans (nil _) (decided-walk 1 x false ((x , false) ∷ δ) (y , tt) u)

    -- `x` is true in `ε`, which is what the path says of it as well.
    late-part : (δ ε : Decisions) → Alike ((x , true) ∷ δ) ε → decided x ε ≡ just true → (f : Nat) → 1 ≤ f
              → each (answers (search f ε late-tree)) (asked δ) ≡ map (true ,_) (walk 1 ε (y , tt))
    late-part δ ε e u (suc f) _ = go (decided y ε) refl
      where
      path : Bool → Route
      path b = (x , true) ∷ (y , b) ∷ []
      old : (b : Bool) → decided y ε ≡ just b → asked δ (path b) ++ [] ≡ map (true ,_) (walk 1 ε (y , tt))
      old b v = trans (nil _) (trans (walk-alike 2 {ε = ε} (λ j → trans (alike-more y b e j) (again y b ε v j)) (x , y , tt)) (decided-walk 1 x true ε (y , tt) u))
      new : decided y ε ≡ nothing → (b : Bool) → asked δ (path b) ≡ (true , b , tt) ∷ []
      new v b = trans (walk-alike 2 (alike-more y b e) (x , y , tt)) (trans (decided-walk 1 x true ((y , b) ∷ ε) (y , tt) still)
        (cong (map (true ,_)) (decided-walk 0 y b ((y , b) ∷ ε) tt (newest y b ε))))
        where
        still : decided x ((y , b) ∷ ε) ≡ just true
        still with sameID x y in q
        ... | false = u
        ... | true with trans (sym u) (trans (cong (λ k → decided k ε) (sameID-sound x y q)) v)
        ...   | ()
      go : (m : Maybe Bool) → decided y ε ≡ m
         → each (answers (searchC m (suc f) ε y (ret (path false)) (ret (path true)))) (asked δ) ≡ map (true ,_) (walk 1 ε (y , tt))
      go (just false) v = old false v
      go (just true)  v = old true v
      go nothing      v = trans (appended (new v false) (trans (nil _) (new v true))) (sym (cong (λ m → map (true ,_) (walkC m 0 ε y tt)) v))

  private
    walked : (δ : Decisions) (f : Nat) → 2 ≤ f → each (answers (search f δ (tree paths))) (asked δ) ≡ walk 2 δ (x , y , tt)
    walked δ (suc (suc f)) _ = go (decided x δ) refl
      where
      split-each : (xs ys : List Route) → each (xs ++ ys) (asked δ) ≡ each xs (asked δ) ++ each ys (asked δ)
      split-each = each-++ (asked δ)
      go : (m : Maybe Bool) → decided x δ ≡ m
         → each (answers (searchC m (suc (suc f)) δ x (ret ((x , false) ∷ [])) late-tree)) (asked δ) ≡ walkC m 1 δ x (y , tt)
      go (just false) u = trans (early-part δ (newest x false δ)) (cong (map (false ,_)) (walk-alike 1 {ε = δ} (again x false δ u) (y , tt)))
      go (just true)  u = late-part δ δ (again x true δ u) u (suc (suc f)) tt
      go nothing      u = appended (trans (sym (nil _)) (early-part δ (newest x false δ)))
        (late-part δ ((x , true) ∷ δ) (λ _ → refl) (newest x true δ) (suc f) tt)

  each-same : {g h : A → List B} → ((a : A) → g a ≡ h a) → (as : List A) → each as g ≡ each as h
  each-same e []       = refl
  each-same e (a ∷ as) = appended (e a) (each-same e as)

  table : (δ : Decisions) (f : Nat) → 2 ≤ f
        → each (answers (search f δ (tree paths))) (completions 2 (x , y , tt) δ) ≡ solved 2 δ (x , y , tt) []
  table δ f p = trans (each-same (λ path → trans (unguarded 2 (follow δ path) (x , y , tt)) (sym (walk-fitting 2 (follow δ path) (x , y , tt)))) (answers (search f δ (tree paths))))
    (trans (walked δ f p) (trans (walk-fitting 2 δ (x , y , tt)) (sym (unguarded 2 δ (x , y , tt)))))
