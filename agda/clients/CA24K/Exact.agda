{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24K, the theorems. Asked about one free alternative over all bits, CA21J's readout
-- has as many tuples as the classes say, or none if the conditions contradict each other. No
-- search shows more, at any fuel. One that shows as many is complete, also if it was cut.
module CA24K.Exact where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; each ; from ; ∈-each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val ; Problem ; All ; _⇔_)
open import CA13H.Brute using (sift ; passes-all) renaming (put to choose)
open import CA13H.Store using (solve ; solve-exact)
open import CA13H.Enumerate using (passes-all-⇔)
open import CA15B.Program using (Bits ; none ; Extends)
open import CA15B.Link using (Keys ; Distinct)
open import CA15B.Count using (fill ; filled)
open import CA15C.Finite using (Once ; size ; size-same ; inl≢inr ; inr-same ; val-discrete ; one-proof)
open import CA18C.Exact using (valuation ; bits ; valuation-bits ; passes-all-top)
open import CA19D.Hide using (entry)
open import CA19D.Spec using (Search ; branch ; Tagged ; outer ; filtered ; expand ; expanded)
open import CA19D.Whole using (narrowed-rows ; entry-rows)
open import CA20E.Count using (Found ; as-path)
open import CA20E.Readout using (rows-before ; readout-specified)
open import CA21J.Tuples using (Selection ; picked ; tuples)
open import CA21J.Exact using (now ; exact ; distinct ; stays ; witness ; no-repeat) renaming (listed to in-list)
open import CA24K.Classes
open import CA24K.Image

------------------------------------------------------------------------
-- The free alternative: nothing is read, nothing shown apart, and nothing asked.

free : (w : Nat) → Found w 0
free w = none w , (tt , branch 0 [])

-- What the readout has for it, under conditions on all names
free-tuples : (w j : Nat) → Selection w j → Problem w → List (Val j)
free-tuples w j s ds = tuples w 0 j s [] ds (free w ∷ [])

Attainable : (w j : Nat) → Selection w j → Problem w → Val j → Set
Attainable w j s ds v = Σ (Val w) λ θ → All w θ ds × (picked w j s θ ≡ v)

private
  to-sift : {A : Set} (P : A → Bool) (xs : List A) {y : A} → y ∈ xs → P y ≡ true → y ∈ sift P xs
  to-sift P (x ∷ xs) {y} (inl refl) e = by (P x) e
    where
    by : (b : Bool) → b ≡ true → x ∈ choose b x (sift P xs)
    by true  _ = inl refl
    by false ()
  to-sift P (x ∷ xs) {y} (inr m) e = by (P x)
    where
    by : (b : Bool) → y ∈ choose b x (sift P xs)
    by true  = inr (to-sift P xs m e)
    by false = to-sift P xs m e

  true-test : {A : Set} (P : A → Bool) (xs : List A) {y : A} → y ∈ sift P xs → P y ≡ true
  true-test P (x ∷ xs) {y} = by (P x) refl
    where
    by : (b : Bool) → P x ≡ b → y ∈ choose b x (sift P xs) → P y ≡ true
    by true  e (inl q) = subst (λ z → P z ≡ true) q e
    by true  e (inr m) = true-test P xs m
    by false e m       = true-test P xs m

  -- Each row of bits is a completion of the free alternative.
  each-row : (w : Nat) (θ : Val w) → Σ (Tagged w 0) λ x → (x ∈ each (free w ∷ []) (rows-before w 0 [])) × (outer (snd x) ≡ θ)
  each-row w θ = (none w , (0 , θ)) , ∈-++ˡ (rows-before w 0 [] (free w)) (subst ((none w , (0 , θ)) ∈_) (sym as-listed) (to-sift _ (expand w 0 (as-path (free w))) there refl)) , refl
    where
    as-listed : rows-before w 0 [] (free w) ≡ filtered w 0 [] (expand w 0 (as-path (free w)))
    as-listed = trans (narrowed-rows w 0 [] (entry w 0 (as-path (free w)))) (cong (filtered w 0 []) (entry-rows w 0 (as-path (free w))))
    no-limit : (n : Nat) (ρ : Bits n) → Extends n (none n) ρ
    no-limit zero    ρ       = tt
    no-limit (suc n) (b , ρ) = tt , no-limit n ρ
    there : (none w , (0 , θ)) ∈ expand w 0 (as-path (free w))
    there = from (∈-each (fill w (none w)) (λ ρ → (none w , (0 , valuation w ρ)) ∷ [])) (bits w θ , from (filled w (none w) (bits w θ)) (no-limit w (bits w θ)) , inl (cong (λ θ → none w , (0 , θ)) (valuation-bits w θ)))

free-exact : (w j : Nat) (s : Selection w j) (ds : Problem w) (v : Val j) → v ∈ free-tuples w j s ds ⇔ Attainable w j s ds v
free-exact w j s ds v = (λ m → let x , _ , q , e = witness w 0 [] j s ds (free w ∷ []) v m in outer (snd x) , fst (passes-all-⇔ w ds (outer (snd x))) q , e)
  , λ { (θ , a , refl) → let x , m , e = each-row w θ in
      subst (λ θ → picked w j s θ ∈ free-tuples w j s ds) e (in-list w 0 [] j s ds (free w ∷ []) x m (subst (λ θ → passes-all w ds θ ≡ true) (sym e) (snd (passes-all-⇔ w ds θ) a))) }

------------------------------------------------------------------------
-- 1. The number of its tuples

private
  empty : {A : Set} (xs : List A) → ((a : A) → a ∈ xs → ⊥) → size xs ≡ 0
  empty []       h = refl
  empty (x ∷ xs) h = ⊥-elim (h x (inl refl))

free-number : (w j : Nat) (s : Selection w j) (ds : Problem w) → size (free-tuples w j s ds) ≡ power (free-classes w j s ds)
free-number w j s ds with solve w ds | solve-exact w ds
... | nothing | no-row = empty _ λ v m → let θ , a , _ = fst (free-exact w j s ds v) m in no-row θ a
... | just σ  | rows   = trans (size-same (free-tuples w j s ds) (image w j σ r) (no-repeat w 0 [] j s ds (free w ∷ [])) (image-once w j σ r)
    (λ v m → let θ , a , e = fst (free-exact w j s ds v) m in snd (image-exact w j σ r v) (θ , snd (rows θ) a , trans (as-row-read w j s θ) e))
    (λ v m → let θ , i , e = fst (image-exact w j σ r v) m in snd (free-exact w j s ds v) (θ , fst (rows θ) i , trans (sym (as-row-read w j s θ)) e)))
    (image-size w j σ r)
  where r = as-row w j s

-- Contradicting conditions, and only they, leave no tuple.
none-left : (w j : Nat) (s : Selection w j) (ds : Problem w) → free-classes w j s ds ≡ nothing → (θ : Val w) → All w θ ds → ⊥
none-left w j s ds e with solve w ds | solve-exact w ds
none-left w j s ds e  | nothing | no-row = no-row
none-left w j s ds () | just σ  | rows

------------------------------------------------------------------------
-- 2. Every search

private
  without : {A : Set} {a : A} (ys : List A) → a ∈ ys → List A
  without (y ∷ ys) (inl _) = ys
  without (y ∷ ys) (inr m) = y ∷ without ys m

  without-size : {A : Set} {a : A} (ys : List A) (m : a ∈ ys) → size ys ≡ suc (size (without ys m))
  without-size (y ∷ ys) (inl _) = refl
  without-size (y ∷ ys) (inr m) = cong suc (without-size ys m)

  still : {A : Set} {a b : A} (ys : List A) (m : a ∈ ys) → b ∈ ys → (b ≡ a → ⊥) → b ∈ without ys m
  still (y ∷ ys) (inl e) (inl f) n = ⊥-elim (n (trans (sym f) e))
  still (y ∷ ys) (inl e) (inr k) n = k
  still (y ∷ ys) (inr m) (inl f) n = inl f
  still (y ∷ ys) (inr m) (inr k) n = inr (still ys m k n)

  -- For each member one element is taken out of the other list.
  no-longer : {A : Set} (xs ys : List A) → Once xs → ((a : A) → a ∈ xs → a ∈ ys) → size xs ≤ size ys
  no-longer []       ys o f = tt
  no-longer (x ∷ xs) ys o f = subst (suc (size xs) ≤_) (sym (without-size ys m))
    (no-longer xs (without ys m) (λ a p q → inr-same (o a (inr p) (inr q))) λ a k → still ys m (f a (inr k)) λ e → inl≢inr (o a (inl (sym e)) (inr k)))
    where m = f x (inl refl)

  not-below-itself : (n : Nat) → suc n ≤ n → ⊥
  not-below-itself (suc n) p = not-below-itself n p

module _ (n k j : Nat) (key : Keys n) (d : Distinct n key) (s : Selection (k + n) j) (cs : Problem k) (t : Search n k) where

  private
    w  = k + n
    ds = of-all n k cs
    tuples-at : Nat → List (Val j)
    tuples-at = now n k j key d s cs t

  shown-attainable : (f : Nat) (v : Val j) → v ∈ tuples-at f → Attainable w j s ds v
  shown-attainable f v m = let x , i , e = fst (exact n k j key d s cs t f v) m in
    outer (snd x) , fst (passes-all-⇔ w ds (outer (snd x))) (trans (passes-all-top n k cs (outer (snd x))) (true-test _ (expanded n k f t) (subst (x ∈_) (readout-specified n k key d f cs t) i))) , e

  private
    in-free : (f : Nat) (v : Val j) → v ∈ tuples-at f → v ∈ free-tuples w j s ds
    in-free f v m = snd (free-exact w j s ds v) (shown-attainable f v m)

    number : size (free-tuples w j s ds) ≡ most-tuples n k j s cs
    number = free-number w j s ds

  -- The bound
  at-most : (f : Nat) → size (tuples-at f) ≤ most-tuples n k j s cs
  at-most f = subst (size (tuples-at f) ≤_) number (no-longer (tuples-at f) (free-tuples w j s ds) (distinct n k j key d s cs t f) (in-free f))

  -- A list that reaches it has every tuple that the conditions allow. The status isn't asked.
  complete : (f : Nat) → size (tuples-at f) ≡ most-tuples n k j s cs → (v : Val j) → v ∈ tuples-at f ⇔ Attainable w j s ds v
  complete f e v = shown-attainable f v , λ a → by (search-list (tuples-at f)) a
    where
    search-list : (xs : List (Val j)) → (v ∈ xs) ⊎ (v ∈ xs → ⊥)
    search-list []       = inr λ ()
    search-list (x ∷ xs) = first (val-discrete j x v) (search-list xs)
      where
      first : Dec (x ≡ v) → (v ∈ xs) ⊎ (v ∈ xs → ⊥) → (v ∈ (x ∷ xs)) ⊎ (v ∈ (x ∷ xs) → ⊥)
      first (yes p) _       = inl (inl p)
      first (no q)  (inl m) = inl (inr m)
      first (no q)  (inr r) = inr λ { (inl p) → q p ; (inr m) → r m }
    by : (v ∈ tuples-at f) ⊎ (v ∈ tuples-at f → ⊥) → Attainable w j s ds v → v ∈ tuples-at f
    by (inl m) a = m
    by (inr o) a = ⊥-elim (not-below-itself (size (tuples-at f)) (subst (suc (size (tuples-at f)) ≤_) (trans number (sym e))
      (no-longer (v ∷ tuples-at f) (free-tuples w j s ds) once within)))
      where
      once : Once (v ∷ tuples-at f)
      once a (inl p) (inl q) = cong inl (one-proof j p q)
      once a (inl p) (inr m) = ⊥-elim (o (subst (_∈ tuples-at f) (sym p) m))
      once a (inr m) (inl p) = ⊥-elim (o (subst (_∈ tuples-at f) (sym p) m))
      once a (inr m) (inr l) = cong inr (distinct n k j key d s cs t f a m l)
      within : (a : Val j) → a ∈ (v ∷ tuples-at f) → a ∈ free-tuples w j s ds
      within _ (inl refl) = snd (free-exact w j s ds v) a
      within a (inr m)    = in-free f a m

  -- So more fuel brings nothing new.
  nothing-new : (f : Nat) → size (tuples-at f) ≡ most-tuples n k j s cs → (g : Nat) (v : Val j) → v ∈ tuples-at (f + g) ⇔ v ∈ tuples-at f
  nothing-new f e g v = (λ m → snd (complete f e v) (shown-attainable (f + g) v m)) , stays n k j key d s cs t f g v
