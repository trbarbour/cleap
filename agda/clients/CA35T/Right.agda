{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T, the theorems. A shared text has the one form just when its places are all different and the references need them in the
-- order in which they stand (1, 2). There is one such form for what the references lead to (3). Every text gets it without a
-- change to any reply, for every request (4). What decodes is spelled in one way, and a text stays as it is just when it has the
-- form (5). CA34T's and CA35N's writers make nothing else, and the strict reader takes nothing else (6).
module CA35T.Right where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; mapMaybe ; sameID ; _≤_ ; ≤-refl ; ≤-suc)
open import CA10C.Fresh using (<-irreflexive)
open import CA10C.Polynomials using (+-zero ; +-suc)
open import CA10D.Agreement using (newest)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (Trie ; leaf ; put) renaming (at to looked-up)
open import CA14C.Program using (Keys ; map)
open import CA14F.Rank using (compare)
open import CA15E.Assignments using (same-key ; key-itself)
open import CA19D.Commute using (cong₂)
open import CA22B.Text using (Symbol ; same ; same-text ; same-itself)
open import CA31I.Place using (Place ; place)
open import CA32I.Saved using (Code ; meaning ; Here ; same-plan)
import CA33I.Together as Several
open Several using (Bundle ; bundle ; Header ; header ; Spot ; spot ; present ; untyped ; stands)
open import CA33T.Many using (Rule)
open import CA33T.Right using (place-of)
open import CA34N.Restore using (same-run)
open import CA34T.Once
open import CA34T.Right using (Different ; each-once ; still-there ; all-found ; at-map ; Follows ; judges ; Judges ; written-by-numbers)
open import CA35N.Indexed
open import CA35N.Right using (spell-same ; route-same ; count ; as-scanned ; as-before)
open import CA35T.Canonical

private
  only-right : {A B : Set} {x y : B} → _≡_ {A = A ⊎ B} (inr x) (inr y) → x ≡ y
  only-right {x = x} e = cong (λ { (inl _) → x ; (inr z) → z }) e

  only-just : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  only-just {x = x} e = cong (λ { nothing → x ; (just z) → z }) e

  unlike : {A B X : Set} {a : A} {b : B} → _≡_ {A = A ⊎ B} (inl a) (inr b) → X
  unlike ()

  none : {A X : Set} {a : A} → nothing ≡ just a → X
  none ()

------------------------------------------------------------------------
-- 1. THE FORM

spot-only : (x y : Spot) → spot-key x ≡ spot-key y → x ≡ y
spot-only (spot π bs) (spot ρ cs) e = cong₂ spot (route-same π ρ (fst S) (snd S)) (fst B)
  where
  B = spell-same bs cs (spell (signs π) (names π)) (spell (signs ρ) (names ρ)) e
  S = spell-same (signs π) (signs ρ) (names π) (names ρ) (snd B)

only : (x y : Spot) → same-spot x y ≡ true → x ≡ y
only x y e = spot-only x y (same-key (spot-key x) (spot-key y) e)

self : (x : Spot) → same-spot x x ≡ true
self x = key-itself (spot-key x)

-- `n` places were needed so far, the first ones. Each reference is to one of these or to the next one. In the end all `m` were needed.
In-order : Nat → List Reference → Nat → Set
In-order n []             m = n ≡ m
In-order n (nothing ∷ is) m = In-order n is m
In-order n (just i ∷ is)  m = ((suc i ≤ n) × In-order n is m) ⊎ ((i ≡ n) × In-order (suc n) is m)

Canonical : Shared → Set
Canonical (bundle _ zs , is) = Different same-spot zs × In-order 0 is (count zs)

------------------------------------------------------------------------
-- 2. WHAT IS WRITTEN AGAIN HAS IT

module _ {P : Set} (key : P → ID) where

  private
    -- The index knows no number that wasn't given yet.
    Below : Nat → Trie Nat → Set
    Below n T = (k : ID) (i : Nat) → looked-up T k ≡ just i → suc i ≤ n

    one-more : (n : Nat) (T : Trie Nat) (k : ID) → Below n T → Below (suc n) (put k n T)
    one-more n T k b l i e = by (sameID l k) (trans (sym (at-put k n T l)) e)
      where
      by : (s : Bool) → newest s n (looked-up T l) ≡ just i → suc i ≤ suc n
      by true  q = subst (λ j → suc j ≤ suc n) (only-just q) (≤-refl n)
      by false q = ≤-suc (suc i) n (b l i q)

  in-order : (n : Nat) (T : Trie Nat) (xs : List (Maybe P)) → Below n T → In-order n (snd (pass key n T xs)) (count (fst (pass key n T xs)) + n)
  in-order n T []             b = refl
  in-order n T (nothing ∷ xs) b = in-order n T xs b
  in-order n T (just x ∷ xs)  b = by (looked-up T (key x)) refl
    where
    by : (m : Maybe Nat) → looked-up T (key x) ≡ m → In-order n (snd (passF key m n T x (key x) xs)) (count (fst (passF key m n T x (key x) xs)) + n)
    by (just i) e = inl (b (key x) i e , in-order n T xs b)
    by nothing  e = inr (refl , subst (In-order (suc n) (snd r)) (+-suc (count (fst r)) n) (in-order (suc n) (put (key x) n T) xs (one-more n T (key x) b)))
      where
      r = pass key (suc n) (put (key x) n T) xs

canonical-again : (h : Header) (xs : List (Maybe Spot)) → Canonical (again h xs)
canonical-again h xs = subst (λ r → Different same-spot (fst r)) (sym (as-scanned same-spot only self spot-key (λ _ _ → refl) xs)) (each-once same-spot only self (present xs))
                     , subst (In-order 0 (snd r)) (+-zero (count (fst r))) (in-order spot-key 0 leaf xs λ _ _ ())
  where
  r = pass spot-key 0 leaf xs

-- And each reference leads to what it led to.
module _ {A : Set} where

  map-same : (xs : List A) → map (λ x → x) xs ≡ xs
  map-same []       = refl
  map-same (x ∷ xs) = cong (x ∷_) (map-same xs)

  maybe-same : (xs : List (Maybe A)) → map (mapMaybe λ x → x) xs ≡ xs
  maybe-same []             = refl
  maybe-same (nothing ∷ xs) = cong (nothing ∷_) (maybe-same xs)
  maybe-same (just x ∷ xs)  = cong (just x ∷_) (maybe-same xs)

leads-to : Shared → Refusal ⊎ List (Maybe Spot)
leads-to (bundle _ zs , is) = resolved zs is

head-of : Shared → Header
head-of (bundle h _ , _) = h

again-leads : (h : Header) (xs : List (Maybe Spot)) → leads-to (again h xs) ≡ inr xs
again-leads h xs = trans (cong (λ r → resolved (fst r) (snd r)) (as-scanned same-spot only self spot-key (λ _ _ → refl) xs))
  (trans (cong (λ zs → resolved zs (references-of same-spot ds xs)) (sym (map-same ds)))
    (trans (all-found same-spot only self (λ x → x) ds xs (still-there same-spot only self (present xs))) (cong inr (maybe-same xs))))
  where
  ds = distinct same-spot (present xs)

------------------------------------------------------------------------
-- 3. THERE IS ONE

module _ {A : Set} where

  private
    no-cons : {X : Set} {x : A} {xs : List A} → [] ≡ x ∷ xs → X
    no-cons ()

  -- Two lists with the same at each place
  by-places : (xs ys : List A) → ((i : Nat) → at xs i ≡ at ys i) → xs ≡ ys
  by-places []       []       e = refl
  by-places []       (y ∷ ys) e = none (e 0)
  by-places (x ∷ xs) []       e = none (sym (e 0))
  by-places (x ∷ xs) (y ∷ ys) e = cong₂ _∷_ (only-just (e 0)) (by-places xs ys λ i → e (suc i))

  behind-all : (xs : List A) (i : Nat) → count xs ≤ i → at xs i ≡ nothing
  behind-all []       i       _ = refl
  behind-all (x ∷ xs) (suc i) l = behind-all xs i l

  within : (xs : List A) (i : Nat) → suc i ≤ count xs → Σ A λ x → at xs i ≡ just x
  within (x ∷ xs) zero    _ = x , refl
  within (x ∷ xs) (suc i) l = within xs i l

  is-in : (xs : List A) (i : Nat) (x : A) → at xs i ≡ just x → x ∈ xs
  is-in (y ∷ xs) zero    x e = inl (only-just e)
  is-in (y ∷ xs) (suc i) x e = inr (is-in xs i x e)

  at-once : (alike : A → A → Bool) (xs : List A) → Different alike xs → (i j : Nat) (x : A) → at xs i ≡ just x → at xs j ≡ just x → i ≡ j
  at-once alike (y ∷ xs) d       zero    zero    x a b = refl
  at-once alike (y ∷ xs) (d , _) zero    (suc j) x a b = ⊥-elim (d (subst (_∈ xs) (sym (only-just a)) (is-in xs j x b)))
  at-once alike (y ∷ xs) (d , _) (suc i) zero    x a b = ⊥-elim (d (subst (_∈ xs) (sym (only-just b)) (is-in xs i x a)))
  at-once alike (y ∷ xs) (_ , d) (suc i) (suc j) x a b = cong suc (at-once alike xs d i j x a b)

  -- Two such pairs that lead to the same have the same first `n` places. Then they are the same.
  one-form : (alike : A → A → Bool) (xs ys : List A) → Different alike xs → Different alike ys
           → (n : Nat) → ((i : Nat) → suc i ≤ n → at xs i ≡ at ys i) → (is js : List Reference) (zs : List (Maybe A))
           → In-order n is (count xs) → In-order n js (count ys) → Follows xs is zs → Follows ys js zs → (is ≡ js) × ((i : Nat) → at xs i ≡ at ys i)
  one-form alike xs ys D E n q []             []             []            refl b    _       _       = refl , λ i → by i (compare n i)
    where
    by : (i : Nat) → (n ≤ i) ⊎ (suc i ≤ n) → at xs i ≡ at ys i
    by i (inr l) = q i l
    by i (inl l) = trans (behind-all xs i l) (sym (behind-all ys i (subst (_≤ i) b l)))
  one-form alike xs ys D E n q (nothing ∷ is) (nothing ∷ js) (nothing ∷ zs) a    b    u       v       = cong (nothing ∷_) (fst R) , snd R
    where
    R = one-form alike xs ys D E n q is js zs a b u v
  one-form alike xs ys D E n q (just i ∷ is)  (just j ∷ js)  (just z ∷ zs)  a    b    (u , U) (v , V) = by a b
    where
    Goal = ((just i ∷ is) ≡ (just j ∷ js)) × ((i : Nat) → at xs i ≡ at ys i)
    ready : i ≡ j → (is ≡ js) × ((i : Nat) → at xs i ≡ at ys i) → Goal
    ready e R = cong₂ _∷_ (cong just e) (fst R) , snd R
    by : (suc i ≤ n) × In-order n is (count xs) ⊎ (i ≡ n) × In-order (suc n) is (count xs) → (suc j ≤ n) × In-order n js (count ys) ⊎ (j ≡ n) × In-order (suc n) js (count ys) → Goal
    by (inl (l , a)) (inl (m , b))    = ready (at-once alike ys E i j z (trans (sym (q i l)) u) v) (one-form alike xs ys D E n q is js zs a b U V)
    by (inl (l , a)) (inr (refl , b)) = ⊥-elim (<-irreflexive n (subst (λ k → suc k ≤ n) (at-once alike ys E i n z (trans (sym (q i l)) u) v) l))
    by (inr (refl , a)) (inl (m , b)) = ⊥-elim (<-irreflexive n (subst (λ k → suc k ≤ n) (at-once alike xs D j n z (trans (q j m) v) u) m))
    by (inr (refl , a)) (inr (e , b)) = ready (sym e) (one-form alike xs ys D E (suc n) more is js zs a b U V)
      where
      more : (k : Nat) → suc k ≤ suc n → at xs k ≡ at ys k
      more k l = or (compare n k)
        where
        or : (n ≤ k) ⊎ (suc k ≤ n) → at xs k ≡ at ys k
        or (inr m) = q k m
        or (inl m) = subst (λ k → at xs k ≡ at ys k) (both n k m l) (trans u (sym (trans (cong (at ys) (sym e)) v)))
          where
          both : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
          both zero    zero    _ _ = refl
          both zero    (suc _) _ ()
          both (suc _) zero    ()
          both (suc a) (suc b) l m = cong suc (both a b l m)
  one-form alike xs ys D E n q []            js            (_ ∷ _)       a b ()
  one-form alike xs ys D E n q []            (nothing ∷ _) []            a b _ ()
  one-form alike xs ys D E n q []            (just _ ∷ _)  []            a b _ ()
  one-form alike xs ys D E n q (nothing ∷ _) js            []            a b ()
  one-form alike xs ys D E n q (nothing ∷ _) js            (just _ ∷ _)  a b ()
  one-form alike xs ys D E n q (nothing ∷ _) []            (nothing ∷ _) a b _ ()
  one-form alike xs ys D E n q (nothing ∷ _) (just _ ∷ _)  (nothing ∷ _) a b _ ()
  one-form alike xs ys D E n q (just _ ∷ _)  js            []            a b ()
  one-form alike xs ys D E n q (just _ ∷ _)  js            (nothing ∷ _) a b ()
  one-form alike xs ys D E n q (just _ ∷ _)  []            (just _ ∷ _)  a b _ ()
  one-form alike xs ys D E n q (just _ ∷ _)  (nothing ∷ _) (just _ ∷ _)  a b _ ()

-- What leads somewhere follows, and what is in order leads somewhere.
follows : {A : Set} (xs : List A) (is : List Reference) (ys : List (Maybe A)) → resolved xs is ≡ inr ys → Follows xs is ys
follows xs is ys e = subst (Judges xs is) e (judges xs is)

module _ {A : Set} (xs : List A) where

  private
    grows : (n m : Nat) (is : List Reference) → In-order n is m → n ≤ m
    grows n .n []             refl          = ≤-refl n
    grows n m  (nothing ∷ is) a             = grows n m is a
    grows n m  (just i ∷ is)  (inl (_ , a)) = grows n m is a
    grows n m  (just i ∷ is)  (inr (_ , a)) = ≤-trans n (suc n) m (≤-suc n n (≤-refl n)) (grows (suc n) m is a)

  all-lead : (n : Nat) (is : List Reference) → In-order n is (count xs) → Σ (List (Maybe A)) λ ys → resolved xs is ≡ inr ys
  all-lead n []             a = [] , refl
  all-lead n (nothing ∷ is) a = (nothing ∷ fst R) , cong (joined nothing) (snd R)
    where
    R = all-lead n is a
  all-lead n (just i ∷ is)  a = by a
    where
    there : suc i ≤ count xs → (Σ (List (Maybe A)) λ ys → resolved xs is ≡ inr ys) → Σ (List (Maybe A)) λ ys → resolved xs (just i ∷ is) ≡ inr ys
    there l (ys , e) = (just (fst x) ∷ ys) , cong₂ (followed i) (snd x) e
      where
      x = within xs i l
    by : (suc i ≤ n) × In-order n is (count xs) ⊎ (i ≡ n) × In-order (suc n) is (count xs) → Σ (List (Maybe A)) λ ys → resolved xs (just i ∷ is) ≡ inr ys
    by (inl (l , a))    = there (≤-trans (suc i) n (count xs) l (grows n (count xs) is a)) (all-lead n is a)
    by (inr (refl , a)) = there (grows (suc n) (count xs) is a) (all-lead (suc n) is a)

-- THE ONE FORM: with the same header, two that lead to the same are the same.
unique : (s t : Shared) (xs : List (Maybe Spot)) → Canonical s → Canonical t → head-of s ≡ head-of t → leads-to s ≡ inr xs → leads-to t ≡ inr xs → s ≡ t
unique (bundle h zs , is) (bundle _ ws , js) xs (D , a) (E , b) refl u v =
  cong₂ (λ zs is → bundle h zs , is) (by-places zs ws (snd R)) (fst R)
  where
  R = one-form same-spot zs ws D E 0 (λ _ ()) is js xs a b (follows zs is xs u) (follows ws js xs v)

-- So this is what it means to have the form.
normal-keeps : (s : Shared) → Canonical s → normal s ≡ s
normal-keeps s@(bundle h zs , is) C = by (all-lead zs 0 is (snd C))
  where
  by : (Σ (List (Maybe Spot)) λ ys → resolved zs is ≡ inr ys) → normal s ≡ s
  by (ys , e) = trans (cong (renumbered s) e) (unique (again h ys) s ys (canonical-again h ys) C refl (again-leads h ys) e)

normal-leads : (s : Shared) (ys : List (Maybe Spot)) → leads-to s ≡ inr ys → normal s ≡ again (head-of s) ys
normal-leads s ys e = cong (renumbered s) e

kept-only : (s : Shared) (ys : List (Maybe Spot)) → leads-to s ≡ inr ys → normal s ≡ s → Canonical s
kept-only s ys e k = subst Canonical (trans (sym (normal-leads s ys e)) k) (canonical-again (head-of s) ys)

------------------------------------------------------------------------
-- 4. NO REPLY CHANGES

module _ {A B : Set} (h : A → B) where

  mapped : Refusal ⊎ List (Maybe A) → Refusal ⊎ List (Maybe B)
  mapped (inl r)  = inl r
  mapped (inr ys) = inr (map (mapMaybe h) ys)

  resolved-map : (xs : List A) (is : List Reference) → resolved (map h xs) is ≡ mapped (resolved xs is)
  resolved-map xs []             = refl
  resolved-map xs (nothing ∷ is) = trans (cong (joined nothing) (resolved-map xs is)) (by (resolved xs is))
    where
    by : (r : Refusal ⊎ List (Maybe A)) → joined nothing (mapped r) ≡ mapped (joined nothing r)
    by (inl _) = refl
    by (inr _) = refl
  resolved-map xs (just i ∷ is)  = trans (cong₂ (followed i) (at-map h xs i) (resolved-map xs is)) (by (at xs i) (resolved xs is))
    where
    by : (m : Maybe A) (r : Refusal ⊎ List (Maybe A)) → followed i (mapMaybe h m) (mapped r) ≡ mapped (followed i m r)
    by nothing  _       = refl
    by (just _) (inl _) = refl
    by (just _) (inr _) = refl

normal-head : (s : Shared) → head-of (normal s) ≡ head-of s
normal-head s = by (leads-to s)
  where
  by : (r : Refusal ⊎ List (Maybe Spot)) → head-of (renumbered s r) ≡ head-of s
  by (inl _) = refl
  by (inr _) = refl

normal-same : (s : Shared) → leads-to (normal s) ≡ leads-to s
normal-same s = by (leads-to s) refl
  where
  by : (r : Refusal ⊎ List (Maybe Spot)) → leads-to s ≡ r → leads-to (renumbered s r) ≡ leads-to s
  by (inl _)  e = refl
  by (inr ys) e = trans (again-leads (head-of s) ys) (sym e)

module _ (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  -- The reply depends only on the header and on what the references lead to.
  depends-only : (s t : Shared) → head-of s ≡ head-of t → leads-to s ≡ leads-to t → known c f δ g (just s) ≡ known c f δ g (just t)
  depends-only (bundle (header v d h ε) zs , is) (bundle _ ws , js) refl e = by (v == this-version) (same-plan c d) (same-run f δ h ε)
    where
    each : (zs : List Spot) (is : List Reference) → resolved (map g (map (stands c f δ) zs)) is ≡ mapped g (mapped (stands c f δ) (resolved zs is))
    each zs is = trans (resolved-map g (map (stands c f δ) zs) is) (cong (mapped g) (resolved-map (stands c f δ) zs is))
    by : (a b r : Bool) → behind c f δ g (Several.compared c f δ a b r zs) is ≡ behind c f δ g (Several.compared c f δ a b r ws) js
    by false _     _     = refl
    by true  false _     = refl
    by true  true  false = refl
    by true  true  true  = trans (each zs is) (trans (cong (λ r → mapped g (mapped (stands c f δ) r)) e) (sym (each ws js)))

  -- For every text, whoever wrote it, and every request: each result, each miss and each refusal is as before.
  same-reply : (text : List Symbol) → seen c f δ g (normalised text) ≡ seen c f δ g text
  same-reply text = by (decode text) refl
    where
    by : (m : Maybe Shared) → decode text ≡ m → known c f δ g (decode (rewritten text m)) ≡ known c f δ g (decode text)
    by nothing  _ = refl
    by (just s) e = trans (cong (known c f δ g) (decoded (normal s))) (trans (depends-only (normal s) s (normal-head s) (normal-same s)) (cong (known c f δ g) (sym e)))

------------------------------------------------------------------------
-- 5. BYTE FOR BYTE

-- What decodes is written back as it was, in the one form or not: numbers are spelled in one way.
round-trip : (text : List Symbol) (s : Shared) → decode text ≡ just s → encode s ≡ text
round-trip text s e = sym (only-its-text s text e)

encode-only : (s t : Shared) → encode s ≡ encode t → s ≡ t
encode-only s t e = only-just (trans (sym (decoded s)) (trans (cong decode e) (decoded t)))

normalised-is : (text : List Symbol) (s : Shared) → decode text ≡ just s → normalised text ≡ encode (normal s)
normalised-is text s e = cong (rewritten text) e

-- A text whose references lead somewhere stays as it is just when it has the form.
stays : (text : List Symbol) (s : Shared) → decode text ≡ just s → Canonical s → normalised text ≡ text
stays text s e C = trans (normalised-is text s e) (trans (cong encode (normal-keeps s C)) (round-trip text s e))

stays-only : (text : List Symbol) (s : Shared) (ys : List (Maybe Spot)) → decode text ≡ just s → leads-to s ≡ inr ys → normalised text ≡ text → Canonical s
stays-only text s ys e l k = kept-only s ys l (encode-only (normal s) s (trans (sym (normalised-is text s e)) (trans k (sym (round-trip text s e)))))

-- The others that stay
untouched : (text : List Symbol) → decode text ≡ nothing → normalised text ≡ text
untouched text e = cong (rewritten text) e

nowhere-stays : (text : List Symbol) (s : Shared) (r : Refusal) → decode text ≡ just s → leads-to s ≡ inl r → normalised text ≡ text
nowhere-stays text s r e l = trans (normalised-is text s e) (trans (cong (λ r → encode (renumbered s r)) l) (round-trip text s e))

-- Once is enough.
normal-twice : (s : Shared) → normal (normal s) ≡ normal s
normal-twice s = by (leads-to s) refl
  where
  by : (r : Refusal ⊎ List (Maybe Spot)) → leads-to s ≡ r → normal (renumbered s r) ≡ renumbered s r
  by (inl _)  e = cong (renumbered s) e
  by (inr ys) e = normal-keeps (again (head-of s) ys) (canonical-again (head-of s) ys)

twice : (text : List Symbol) → normalised (normalised text) ≡ normalised text
twice text = by (decode text) refl
  where
  by : (m : Maybe Shared) → decode text ≡ m → normalised (rewritten text m) ≡ rewritten text m
  by nothing  e = cong (rewritten text) e
  by (just s) e = trans (normalised-is (encode (normal s)) (normal s) (decoded (normal s))) (cong encode (normal-twice s))

-- Two texts get one text just when they have the same header and their references lead to the same.
module _ (text other : List Symbol) (s t : Shared) (ys zs : List (Maybe Spot)) (e : decode text ≡ just s) (o : decode other ≡ just t) (l : leads-to s ≡ inr ys) (m : leads-to t ≡ inr zs) where

  one-text : head-of s ≡ head-of t → ys ≡ zs → normalised text ≡ normalised other
  one-text h q = trans (normalised-is text s e) (trans (cong encode (trans (normal-leads s ys l) (trans (cong₂ again h q) (sym (normal-leads t zs m))))) (sym (normalised-is other t o)))

  only-one-text : normalised text ≡ normalised other → (head-of s ≡ head-of t) × (ys ≡ zs)
  only-one-text q = trans (sym (normal-head s)) (trans (cong head-of n) (normal-head t))
                  , only-right (trans (sym l) (trans (sym (normal-same s)) (trans (cong leads-to n) (trans (normal-same t) m))))
    where
    n = encode-only (normal s) (normal t) (trans (sym (normalised-is text s e)) (trans q (normalised-is other t o)))

------------------------------------------------------------------------
-- 6. THE WRITERS AND THE STRICT READER

-- A key that is made after a function is the key of the function's result.
pass-map : {P Q : Set} (u : P → Q) (key : P → ID) (key′ : Q → ID) → ((x : P) → key x ≡ key′ (u x)) → (n : Nat) (T : Trie Nat) (xs : List (Maybe P))
         → pass key′ n T (map (mapMaybe u) xs) ≡ (map u (fst (pass key n T xs)) , snd (pass key n T xs))
pass-map u key key′ q n T []             = refl
pass-map u key key′ q n T (nothing ∷ xs) = cong (missed key′) (pass-map u key key′ q n T xs)
pass-map u key key′ q n T (just x ∷ xs)  = trans (cong (λ k → passK key′ n T (u x) k (map (mapMaybe u) xs)) (sym (q x))) (by (looked-up T (key x)))
  where
  by : (m : Maybe Nat) → passF key′ m n T (u x) (key x) (map (mapMaybe u) xs) ≡ (map u (fst (passF key m n T x (key x) xs)) , snd (passF key m n T x (key x) xs))
  by (just i) = cong (earlier key′ i) (pass-map u key key′ q n T xs)
  by nothing  = cong (new key′ n (u x)) (pass-map u key key′ q (suc n) (put (key x) n T) xs)

module _ (c : Code) (f : Nat) (δ : Decisions) where

  -- CA34T's form of any places and misses is the one form of them.
  shared-is : (xs : List (Maybe (Place f δ (meaning c)))) → as-shared c f δ xs ≡ again (header this-version c f δ) (map (mapMaybe (untyped c f δ)) xs)
  shared-is xs = trans (sym (as-before c f δ xs)) (cong (λ r → bundle (header this-version c f δ) (fst r) , snd r) (sym (pass-map (untyped c f δ) key spot-key (λ { (place _ _) → refl }) 0 leaf xs)))

  written-stays : (m : Nat) (ws : Keys m) (r : Rule) (ks : List Nat) → normalised (write-once c f δ m ws r ks) ≡ write-once c f δ m ws r ks
  written-stays m ws r ks = subst (λ t → normalised t ≡ t) (sym (trans (written-by-numbers c f δ m ws r ks) (cong encode (shared-is xs))))
    (stays (encode s) s (decoded s) (canonical-again (header this-version c f δ) (map (mapMaybe (untyped c f δ)) xs)))
    where
    xs = map (place-of c f δ m ws) ks
    s  = again (header this-version c f δ) (map (mapMaybe (untyped c f δ)) xs)

  module _ {B : Set} (g : Maybe (Here c f δ) → B) where

    -- The strict reader takes what CA34T's reader takes and what has the form, and says the same.
    strictly-takes : (text : List Symbol) (ys : List (Maybe B)) → normalised text ≡ text → seen c f δ g text ≡ inr ys → strictly c f δ g text ≡ inr ys
    strictly-takes text ys n e = cong₂ (only-if c f δ g) (trans (cong (λ t → same t text) n) (same-itself text)) e

    strictly-only : (text : List Symbol) (ys : List (Maybe B)) → strictly c f δ g text ≡ inr ys → (normalised text ≡ text) × (seen c f δ g text ≡ inr ys)
    strictly-only text ys = by (canonical text) (seen c f δ g text) refl
      where
      by : (b : Bool) (r : Refusal ⊎ List (Maybe B)) → canonical text ≡ b → only-if c f δ g b r ≡ inr ys → (normalised text ≡ text) × (r ≡ inr ys)
      by true  (inr zs) q e = same-text (normalised text) text q , cong inr (only-right e)
      by true  (inl _)  q e = unlike e
      by false (inr _)  q e = unlike e
      by false (inl _)  q e = unlike e

    -- After the normaliser it takes all that CA34T's reader takes.
    strictly-after : (text : List Symbol) (ys : List (Maybe B)) → seen c f δ g text ≡ inr ys → strictly c f δ g (normalised text) ≡ inr ys
    strictly-after text ys e = strictly-takes (normalised text) ys (twice text) (trans (same-reply c f δ g text) e)
