{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B: the two searches compared, for every tree, starting decisions and
-- fuel, so after a cut too. The status is the same and the list is reversed. The
-- positions correspond, each to the one with the same labelled derivation, and the
-- one that is k places from the front goes to the one that is k places from the back.
module CA10B.Mirror where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10B.Provider
open import CA10B.Reader

------------------------------------------------------------------------
-- Status

both-comm : (p q : Status) → both p q ≡ both q p
both-comm exhausted exhausted = refl
both-comm exhausted cut       = refl
both-comm cut       exhausted = refl
both-comm cut       cut       = refl

same-status  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → status (searchᴿ n δ t) ≡ status (search n δ t)
same-statusC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → status (searchCᴿ m n δ i l r) ≡ status (searchC m n δ i l r)
same-status n δ (ret _)        = refl
same-status n δ (choice i l r) = same-statusC (decided i δ) n δ i l r
same-status n δ fail           = refl
same-statusC (just false) n       δ i l r = same-status n δ l
same-statusC (just true)  n       δ i l r = same-status n δ r
same-statusC nothing      zero    δ i l r = refl
same-statusC nothing      (suc n) δ i l r =
  trans (cong (λ p → both p (status (searchᴿ n _ l))) (same-status n _ r))
  (trans (cong (both (status (search n _ r))) (same-status n _ l))
         (both-comm (status (search n _ r)) (status (search n _ l))))

------------------------------------------------------------------------
-- The list

reverse : {A : Set} → List A → List A
reverse []       = []
reverse (x ∷ xs) = reverse xs ++ one x

++-nil : {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-nil []       = refl
++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

reverse-++ : {A : Set} (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
reverse-++ []       ys = sym (++-nil (reverse ys))
reverse-++ (x ∷ xs) ys = trans (cong (_++ one x) (reverse-++ xs ys)) (++-assoc (reverse ys) (reverse xs) (one x))

reversed  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → answers (searchᴿ n δ t) ≡ reverse (answers (search n δ t))
reversedC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
          → answers (searchCᴿ m n δ i l r) ≡ reverse (answers (searchC m n δ i l r))
reversed n δ (ret _)        = refl
reversed n δ (choice i l r) = reversedC (decided i δ) n δ i l r
reversed n δ fail           = refl
reversedC (just false) n       δ i l r = reversed n δ l
reversedC (just true)  n       δ i l r = reversed n δ r
reversedC nothing      zero    δ i l r = refl
reversedC nothing      (suc n) δ i l r =
  trans (cong (_++ answers (searchᴿ n _ l)) (reversed n _ r))
  (trans (cong (reverse (answers (search n _ r)) ++_) (reversed n _ l))
         (sym (reverse-++ (answers (search n _ l)) (answers (search n _ r)))))

------------------------------------------------------------------------
-- The positions. An equation between lists can't say which of two equal values is
-- which, so the correspondence is built along the tree.

flip≅ : {A B : Set} → A ≅ B → B ≅ A
flip≅ f = iso (from f) (to f) (to-from f) (from-to f)

mirror  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
        → v ∈ answers (search n δ t) ≅ v ∈ answers (searchᴿ n δ t)
mirrorC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
        → v ∈ answers (searchC m n δ i l r) ≅ v ∈ answers (searchCᴿ m n δ i l r)
mirror n δ (ret _)        = id≅
mirror n δ (choice i l r) = mirrorC (decided i δ) n δ i l r
mirror n δ fail           = id≅
mirrorC (just false) n       δ i l r = mirror n δ l
mirrorC (just true)  n       δ i l r = mirror n δ r
mirrorC nothing      zero    δ i l r = id≅
mirrorC nothing      (suc n) δ i l r =
  ∈-++ (answers (search n ((i , false) ∷ δ) l)) ∘≅ (mirror n _ l ⊎≅ mirror n _ r) ∘≅ swap⊎
  ∘≅ flip≅ (∈-++ (answers (searchᴿ n ((i , true) ∷ δ) r)))

-- Both positions have the same labelled derivation.
same-label  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A) (m : v ∈ answers (search n δ t))
            → readᴿ n δ t (to (mirror n δ t) m) ≡ sound n δ t m
same-labelC : {A : Set} {v : A} (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → (m : v ∈ answers (searchC d n δ i l r))
            → readCᴿ d n δ i l r (to (mirrorC d n δ i l r) m) ≡ soundC d n δ i l r m
same-label n δ (ret _)        (inl _) = refl
same-label n δ (choice i l r) m = same-labelC (decided i δ) n δ i l r m
same-labelC (just false) n       δ i l r m = same-label n δ l m
same-labelC (just true)  n       δ i l r m = same-label n δ r m
same-labelC nothing      (suc n) δ i l r m with ∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) m
... | inl a = trans (cong (readJᴿ n δ i l r) (to-from (∈-++ (answers (searchᴿ n _ r))) (inr (to (mirror n _ l) a))))
                    (cong inl (same-label n _ l a))
... | inr b = trans (cong (readJᴿ n δ i l r) (to-from (∈-++ (answers (searchᴿ n _ r))) (inl (to (mirror n _ r) b))))
                    (cong inr (same-label n _ r b))

------------------------------------------------------------------------
-- The order

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

-- How many entries stand before a position, equal or not.
index : {A : Set} {v : A} (xs : List A) → v ∈ xs → Nat
index (x ∷ xs) (inl _) = zero
index (x ∷ xs) (inr m) = suc (index xs m)

private
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-nil : (a : Nat) → a + zero ≡ a
  +-nil zero    = refl
  +-nil (suc a) = cong suc (+-nil a)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm a zero    = +-nil a
  +-comm a (suc b) = trans (+-suc a b) (cong suc (+-comm a b))

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  -- The index of an element of `xs ++ ys`, from the side that it is on.
  side : {A : Set} {v : A} (xs ys : List A) → (v ∈ xs) ⊎ (v ∈ ys) → Nat
  side xs ys (inl a) = index xs a
  side xs ys (inr b) = length xs + index ys b

  index-++ : {A : Set} {v : A} (xs ys : List A) (m : (v ∈ xs) ⊎ (v ∈ ys)) → index (xs ++ ys) (∈-++⁺ xs m) ≡ side xs ys m
  index-++ []       ys (inr b)       = refl
  index-++ (x ∷ xs) ys (inl (inl _)) = refl
  index-++ (x ∷ xs) ys (inl (inr a)) = cong suc (index-++ xs ys (inl a))
  index-++ (x ∷ xs) ys (inr b)       = cong suc (index-++ xs ys (inr b))

  -- Read from the split position, as `mirror` meets it.
  index-split : {A : Set} {v : A} (xs ys : List A) (m : v ∈ (xs ++ ys)) → index (xs ++ ys) m ≡ side xs ys (∈-++⁻ xs m)
  index-split xs ys m = trans (cong (index (xs ++ ys)) (sym (from-to (∈-++ xs) m))) (index-++ xs ys (∈-++⁻ xs m))

  from-left : (a b k L R : Nat) → suc (a + b) ≡ L → k ≡ R → suc (a + (k + b)) ≡ L + R
  from-left a b k L R refl refl = cong suc (trans (cong (a +_) (+-comm k b)) (sym (+-assoc a b k)))

  from-right : (a b L R : Nat) → suc (a + b) ≡ R → suc ((L + a) + b) ≡ L + R
  from-right a b L R refl = trans (cong suc (+-assoc L a b)) (sym (+-suc L (a + b)))

same-length  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → length (answers (searchᴿ n δ t)) ≡ length (answers (search n δ t))
same-lengthC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → length (answers (searchCᴿ m n δ i l r)) ≡ length (answers (searchC m n δ i l r))
same-length n δ (ret _)        = refl
same-length n δ (choice i l r) = same-lengthC (decided i δ) n δ i l r
same-length n δ fail           = refl
same-lengthC (just false) n       δ i l r = same-length n δ l
same-lengthC (just true)  n       δ i l r = same-length n δ r
same-lengthC nothing      zero    δ i l r = refl
same-lengthC nothing      (suc n) δ i l r =
  trans (length-++ (answers (searchᴿ n _ r)) (answers (searchᴿ n _ l)))
  (trans (cong (_+ length (answers (searchᴿ n _ l))) (same-length n _ r))
  (trans (cong (length (answers (search n _ r)) +_) (same-length n _ l))
  (trans (+-comm (length (answers (search n _ r))) (length (answers (search n _ l))))
         (sym (length-++ (answers (search n _ l)) (answers (search n _ r)))))))

-- As many entries stand before a position in one list as after its image in the other.
opposite  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A) (m : v ∈ answers (search n δ t))
          → suc (index (answers (search n δ t)) m + index (answers (searchᴿ n δ t)) (to (mirror n δ t) m)) ≡ length (answers (search n δ t))
oppositeC : {A : Set} {v : A} (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
          → (m : v ∈ answers (searchC d n δ i l r))
          → suc (index (answers (searchC d n δ i l r)) m + index (answers (searchCᴿ d n δ i l r)) (to (mirrorC d n δ i l r) m))
          ≡ length (answers (searchC d n δ i l r))
opposite n δ (ret _)        (inl _) = refl
opposite n δ (choice i l r) m = oppositeC (decided i δ) n δ i l r m
oppositeC (just false) n       δ i l r m = opposite n δ l m
oppositeC (just true)  n       δ i l r m = opposite n δ r m
oppositeC nothing      (suc n) δ i l r m =
  trans (cong (λ k → suc (k + index (R ++ L′) (to (mirrorC nothing (suc n) δ i l r) m))) (index-split L R₀ m))
  (trans (split (∈-++⁻ L m)) (sym (length-++ L R₀)))
  where
  L  = answers (search n ((i , false) ∷ δ) l)
  R₀ = answers (search n ((i , true) ∷ δ) r)
  L′ = answers (searchᴿ n ((i , false) ∷ δ) l)
  R  = answers (searchᴿ n ((i , true) ∷ δ) r)
  split : (s : (_ ∈ L) ⊎ (_ ∈ R₀))
        → suc (side L R₀ s + index (R ++ L′) (∈-++⁺ R (to swap⊎ (to (mirror n _ l ⊎≅ mirror n _ r) s)))) ≡ length L + length R₀
  split (inl a) = trans (cong (λ k → suc (index L a + k)) (index-++ R L′ (inr (to (mirror n _ l) a))))
    (from-left (index L a) (index L′ (to (mirror n _ l) a)) (length R) (length L) (length R₀) (opposite n _ l a) (same-length n _ r))
  split (inr b) = trans (cong (λ k → suc ((length L + index R₀ b) + k)) (index-++ R L′ (inl (to (mirror n _ r) b))))
    (from-right (index R₀ b) (index R (to (mirror n _ r) b)) (length L) (length R₀) (opposite n _ r b))
