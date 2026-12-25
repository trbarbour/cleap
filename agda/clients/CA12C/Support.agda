{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12C: the keys that one derivation decides anew, in the order in which it
-- meets them. A key that was decided before the derivation began isn't among them,
-- and no key is there twice. The price of CA11E is their number. So it is the size
-- of a set that the first and the last state determine.
module CA12C.Support where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.Follow using (final; finalC; final-keeps)
open import Link.States
open import CA11E.Price using (price; priceC; ≤-antisym)

private variable
  A B : Set
  v w : A

------------------------------------------------------------------------
-- Finite sets of keys, as lists without repetition

Once : List ID → Set
Once xs = (i : ID) (x y : i ∈ xs) → x ≡ y

size : List ID → Nat
size []       = zero
size (_ ∷ xs) = suc (size xs)

size-++ : (xs ys : List ID) → size (xs ++ ys) ≡ size xs + size ys
size-++ []       ys = refl
size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

private
  inl≢inr : {P Q : Set} {p : P} {q : Q} → inl p ≡ inr q → ⊥
  inl≢inr e = subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) e tt

  once-tail : {x : ID} {xs : List ID} → Once (x ∷ xs) → Once xs
  once-tail o i m n = tail (o i (inr m) (inr n))
    where
    tail : {P Q : Set} {q r : Q} → inr {A = P} q ≡ inr r → q ≡ r
    tail {q = q} e = cong (λ { (inl _) → q ; (inr r) → r }) e

  -- A list without one of its positions.
  without : {i : ID} (ys : List ID) → i ∈ ys → List ID
  without (y ∷ ys) (inl _) = ys
  without (y ∷ ys) (inr m) = y ∷ without ys m

  without-size : {i : ID} (ys : List ID) (m : i ∈ ys) → size ys ≡ suc (size (without ys m))
  without-size (y ∷ ys) (inl _) = refl
  without-size (y ∷ ys) (inr m) = cong suc (without-size ys m)

  still : {i j : ID} (ys : List ID) (m : i ∈ ys) → j ∈ ys → (j ≡ i → ⊥) → j ∈ without ys m
  still (y ∷ ys) (inl e) (inl f) n = ⊥-elim (n (trans (sym f) e))
  still (y ∷ ys) (inl e) (inr k) n = k
  still (y ∷ ys) (inr m) (inl f) n = inl f
  still (y ∷ ys) (inr m) (inr k) n = inr (still ys m k n)

size-≤ : (xs ys : List ID) → Once xs → ((i : ID) → i ∈ xs → i ∈ ys) → size xs ≤ size ys
size-≤ []       ys o f = tt
size-≤ (x ∷ xs) ys o f = subst (suc (size xs) ≤_) (sym (without-size ys m))
  (size-≤ xs (without ys m) (once-tail {x} {xs} o) λ i k → still ys m (f i (inr k)) λ e → inl≢inr (o i (inl (sym e)) (inr k)))
  where m = f x (inl refl)

-- Two such lists with the same members have one size, whatever their order.
size-same : (xs ys : List ID) → Once xs → Once ys → ((i : ID) → i ∈ xs → i ∈ ys) → ((i : ID) → i ∈ ys → i ∈ xs) → size xs ≡ size ys
size-same xs ys o p f g = ≤-antisym (size xs) (size ys) (size-≤ xs ys o f) (size-≤ ys xs p g)

------------------------------------------------------------------------
-- The part of a list that passes a test

flip : Bool → Bool
flip true  = false
flip false = true

put : Bool → ID → List ID → List ID
put true  x xs = x ∷ xs
put false x xs = xs

sift : (ID → Bool) → List ID → List ID
sift P []       = []
sift P (x ∷ xs) = put (P x) x (sift P xs)

-- What passes and what doesn't are the whole, and nothing is taken away.
sift-size : (P : ID → Bool) (xs : List ID) → size (sift P xs) + size (sift (λ i → flip (P i)) xs) ≡ size xs
sift-size P []       = refl
sift-size P (x ∷ xs) with P x
... | true  = cong suc (sift-size P xs)
... | false = trans (+-suc (size (sift P xs)) _) (cong suc (sift-size P xs))
  where
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

sift-cong : (P Q : ID → Bool) (xs : List ID) → ((i : ID) → i ∈ xs → P i ≡ Q i) → sift P xs ≡ sift Q xs
sift-cong P Q []       f = refl
sift-cong P Q (x ∷ xs) f = trans (cong (λ b → put b x (sift P xs)) (f x (inl refl))) (cong (put (Q x) x) (sift-cong P Q xs λ i m → f i (inr m)))

sifted : (P : ID → Bool) (xs : List ID) (i : ID) → i ∈ sift P xs → (i ∈ xs) × (P i ≡ true)
sifted P (x ∷ xs) i m with P x in p
sifted P (x ∷ xs) i (inl e) | true = inl e , trans (cong P (sym e)) p
sifted P (x ∷ xs) i (inr m) | true = let k , q = sifted P xs i m in inr k , q
sifted P (x ∷ xs) i m | false      = let k , q = sifted P xs i m in inr k , q

sift-has : (P : ID → Bool) (xs : List ID) (i : ID) → i ∈ xs → P i ≡ true → i ∈ sift P xs
sift-has P (x ∷ xs) i m q with P x in p
sift-has P (x ∷ xs) i (inl e) q | true  = inl e
sift-has P (x ∷ xs) i (inr m) q | true  = inr (sift-has P xs i m q)
sift-has P (x ∷ xs) i (inl e) q | false = ⊥-elim (false≢true (trans (sym p) (trans (cong P e) q)))
sift-has P (x ∷ xs) i (inr m) q | false = sift-has P xs i m q

private
  here-once : {x i : ID} (p q : x ≡ i) → p ≡ q
  here-once = unique same-id

  -- One more key in front, if it wasn't there.
  once-∷ : {x : ID} {xs : List ID} → (x ∈ xs → ⊥) → Once xs → Once (x ∷ xs)
  once-∷ n o i (inl e) (inl f) = cong inl (here-once e f)
  once-∷ {xs = xs} n o i (inl e) (inr k) = ⊥-elim (n (subst (_∈ xs) (sym e) k))
  once-∷ {xs = xs} n o i (inr m) (inl f) = ⊥-elim (n (subst (_∈ xs) (sym f) m))
  once-∷ n o i (inr m) (inr k) = cong inr (o i m k)

sift-once : (P : ID → Bool) (xs : List ID) → Once xs → Once (sift P xs)
sift-once P []       o = o
sift-once P (x ∷ xs) o with P x
... | true  = once-∷ (λ m → inl≢inr (o x (inl refl) (inr (fst (sifted P xs x m))))) (sift-once P xs (once-tail {x} {xs} o))
... | false = sift-once P xs (once-tail {x} {xs} o)

among : List ID → ID → Bool
among []       i = false
among (x ∷ xs) i = is (same-id x i) || among xs i
  where
  is : {P : Set} → Dec P → Bool
  is (yes _) = true
  is (no _)  = false

among-yes : (xs : List ID) (i : ID) → i ∈ xs → among xs i ≡ true
among-yes (x ∷ xs) i m with same-id x i
among-yes (x ∷ xs) i m       | yes e = refl
among-yes (x ∷ xs) i (inl e) | no n  = ⊥-elim (n e)
among-yes (x ∷ xs) i (inr m) | no n  = among-yes xs i m

yes-among : (xs : List ID) (i : ID) → among xs i ≡ true → i ∈ xs
yes-among []       i q = ⊥-elim (false≢true q)
yes-among (x ∷ xs) i q with same-id x i
... | yes e = inl e
... | no n  = inr (yes-among xs i q)

-- The keys of the one that are in the other as well.
shared : List ID → List ID → List ID
shared xs ys = sift (among ys) xs

shared-both : (xs ys : List ID) (i : ID) → i ∈ shared xs ys → (i ∈ xs) × (i ∈ ys)
shared-both xs ys i m = let a , b = sifted (among ys) xs i m in a , yes-among ys i b

both-shared : (xs ys : List ID) (i : ID) → i ∈ xs → i ∈ ys → i ∈ shared xs ys
both-shared xs ys i a b = sift-has (among ys) xs i a (among-yes ys i b)

shared-size-comm : (xs ys : List ID) → Once xs → Once ys → size (shared xs ys) ≡ size (shared ys xs)
shared-size-comm xs ys o p = size-same _ _ (sift-once _ xs o) (sift-once _ ys p) (turn xs ys) (turn ys xs)
  where
  turn : (xs ys : List ID) (i : ID) → i ∈ shared xs ys → i ∈ shared ys xs
  turn xs ys i m = let a , b = shared-both xs ys i m in both-shared ys xs i b a

------------------------------------------------------------------------
-- The support of a derivation

support  : (δ : Decisions) (t : Tree A) → Derivation δ t v → List ID
supportC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → DerivationC m δ i l r v → List ID
support δ (ret _)        d = []
support δ (choice i l r) d = supportC (decided i δ) δ i l r d
supportC (just false) δ i l r d       = support δ l d
supportC (just true)  δ i l r d       = support δ r d
supportC nothing      δ i l r (inl d) = i ∷ support ((i , false) ∷ δ) l d
supportC nothing      δ i l r (inr d) = i ∷ support ((i , true) ∷ δ) r d

-- The price is its size.
price-size  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → price δ t d ≡ size (support δ t d)
price-sizeC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v) → priceC m δ i l r d ≡ size (supportC m δ i l r d)
price-size δ (ret _)        d = refl
price-size δ (choice i l r) d = price-sizeC (decided i δ) δ i l r d
price-sizeC (just false) δ i l r d       = price-size δ l d
price-sizeC (just true)  δ i l r d       = price-size δ r d
price-sizeC nothing      δ i l r (inl d) = cong suc (price-size _ l d)
price-sizeC nothing      δ i l r (inr d) = cong suc (price-size _ r d)

private
  not-here : (δ : Decisions) (i j : ID) (b : Bool) → decided j ((i , b) ∷ δ) ≡ nothing → j ≡ i → ⊥
  not-here δ i j b n e = nothing≢just (trans (sym n) (subst (λ j → decided j ((i , b) ∷ δ) ≡ just b) (sym e) (decided-here i b δ)))

-- A key of the support was open at the start,
support-new  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) (j : ID) → j ∈ support δ t d → decided j δ ≡ nothing
support-newC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ m → (d : DerivationC m δ i l r v)
             → (j : ID) → j ∈ supportC m δ i l r d → decided j δ ≡ nothing
support-new δ (ret _)        d j ()
support-new δ (choice i l r) d j m = support-newC (decided i δ) δ i l r refl d j m
support-newC (just false) δ i l r e d       j m = support-new δ l d j m
support-newC (just true)  δ i l r e d       j m = support-new δ r d j m
support-newC {A = A} nothing δ i l r e = λ { (inl d) → half false l d ; (inr d) → half true r d }
  where
  half : (b : Bool) (u : Tree A) {v : A} (d : Derivation ((i , b) ∷ δ) u v) (j : ID) → j ∈ (i ∷ support ((i , b) ∷ δ) u d) → decided j δ ≡ nothing
  half b u d j (inl s) = subst (λ j → decided j δ ≡ nothing) s e
  half b u d j (inr m) = let n = support-new _ u d j m in trans (sym (decided-other j i b δ (not-here δ i j b n))) n

-- it is decided at the end,
support-decided  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) (j : ID) → j ∈ support δ t d → Σ Bool λ b → decided j (final δ t d) ≡ just b
support-decidedC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v)
                 → (j : ID) → j ∈ supportC m δ i l r d → Σ Bool λ b → decided j (finalC m δ i l r d) ≡ just b
support-decided δ (ret _)        d j ()
support-decided δ (choice i l r) d j m = support-decidedC (decided i δ) δ i l r d j m
support-decidedC (just false) δ i l r d       j m = support-decided δ l d j m
support-decidedC (just true)  δ i l r d       j m = support-decided δ r d j m
support-decidedC {A = A} nothing δ i l r = λ { (inl d) → half false l d ; (inr d) → half true r d }
  where
  half : (b : Bool) (u : Tree A) {v : A} (d : Derivation ((i , b) ∷ δ) u v) (j : ID) → j ∈ (i ∷ support ((i , b) ∷ δ) u d)
       → Σ Bool λ c → decided j (final ((i , b) ∷ δ) u d) ≡ just c
  half b u d j (inl s) = b , final-keeps _ u d j b (subst (λ j → decided j ((i , b) ∷ δ) ≡ just b) s (decided-here i b δ))
  half b u d j (inr m) = support-decided _ u d j m

-- and every key with these two properties is in the support.
new-support  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) (j : ID) (b : Bool) → decided j δ ≡ nothing → decided j (final δ t d) ≡ just b → j ∈ support δ t d
new-supportC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v) (j : ID) (b : Bool)
             → decided j δ ≡ nothing → decided j (finalC m δ i l r d) ≡ just b → j ∈ supportC m δ i l r d
new-support δ (ret _)        d j b n e = ⊥-elim (nothing≢just (trans (sym n) e))
new-support δ (choice i l r) d j b n e = new-supportC (decided i δ) δ i l r d j b n e
new-supportC (just false) δ i l r d       j b n e = new-support δ l d j b n e
new-supportC (just true)  δ i l r d       j b n e = new-support δ r d j b n e
new-supportC {A = A} nothing δ i l r = λ { (inl d) → half false l d ; (inr d) → half true r d }
  where
  half : (c : Bool) (u : Tree A) {v : A} (d : Derivation ((i , c) ∷ δ) u v) (j : ID) (b : Bool)
       → decided j δ ≡ nothing → decided j (final ((i , c) ∷ δ) u d) ≡ just b → j ∈ (i ∷ support ((i , c) ∷ δ) u d)
  half c u d j b n e with same-id i j
  ... | yes s = inl s
  ... | no m  = inr (new-support _ u d j b (trans (decided-other j i c δ λ s → m (sym s)) n) e)

support-once  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → Once (support δ t d)
support-onceC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v) → Once (supportC m δ i l r d)
support-once δ (ret _)        d i ()
support-once δ (choice i l r) d = support-onceC (decided i δ) δ i l r d
support-onceC (just false) δ i l r d = support-once δ l d
support-onceC (just true)  δ i l r d = support-once δ r d
support-onceC {A = A} nothing δ i l r = λ { (inl d) → half false l d ; (inr d) → half true r d }
  where
  half : (b : Bool) (u : Tree A) {v : A} (d : Derivation ((i , b) ∷ δ) u v) → Once (i ∷ support ((i , b) ∷ δ) u d)
  half b u d = once-∷ {xs = support ((i , b) ∷ δ) u d} (λ m → not-here δ i i b (support-new _ u d i m) refl) (support-once _ u d)

-- The keys are choices of the tree.
support-occurs  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) (j : ID) → j ∈ support δ t d → j occurs-in t
support-occursC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v) (j : ID) → j ∈ supportC m δ i l r d → j occurs-in choice i l r
support-occurs δ (ret _)        d j ()
support-occurs δ (choice i l r) d j m = support-occursC (decided i δ) δ i l r d j m
support-occursC (just false) δ i l r d       j m       = inr (inl (support-occurs δ l d j m))
support-occursC (just true)  δ i l r d       j m       = inr (inr (support-occurs δ r d j m))
support-occursC nothing      δ i l r (inl d) j (inl e) = inl (sym e)
support-occursC nothing      δ i l r (inl d) j (inr m) = inr (inl (support-occurs _ l d j m))
support-occursC nothing      δ i l r (inr d) j (inl e) = inl (sym e)
support-occursC nothing      δ i l r (inr d) j (inr m) = inr (inr (support-occurs _ r d j m))

------------------------------------------------------------------------
-- So the price depends on the two states alone: not on the tree, the value or the
-- order of the choices. The states are compared by lookup.

price-of-states : (δ : Decisions) (t : Tree A) (u : Tree B) (d : Derivation δ t v) (e : Derivation δ u w)
                → ((i : ID) → decided i (final δ t d) ≡ decided i (final δ u e)) → price δ t d ≡ price δ u e
price-of-states δ t u d e s = trans (price-size δ t d) (trans
  (size-same _ _ (support-once δ t d) (support-once δ u e) (over t u d e s) (over u t e d λ i → sym (s i))) (sym (price-size δ u e)))
  where
  over : {A B : Set} {v : A} {w : B} (t : Tree A) (u : Tree B) (d : Derivation δ t v) (e : Derivation δ u w)
       → ((i : ID) → decided i (final δ t d) ≡ decided i (final δ u e)) → (i : ID) → i ∈ support δ t d → i ∈ support δ u e
  over t u d e s i m = let b , h = support-decided δ t d i m in new-support δ u e i b (support-new δ t d i m) (trans (sym (s i)) h)
