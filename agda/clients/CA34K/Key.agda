{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K: one key for a question in all orders of its members. The key is the sorted list of them. A pair
-- has two members and a triple three, so the keys of pairs and triples differ. Two questions have the same key
-- just when they are alike in CA31E's sense, which lists the two and the six orders.
module CA34K.Key where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; never)
open import CA13H.Language using (Var ; _⇔_)
open import CA23S.Lists using (both-ways)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Once using (Alike)

private variable
  A : Set
  n : Nat

-- Members by their place, the newest first
place : Var n → Nat
place {suc n} (inl _) = 0
place {suc n} (inr i) = suc (place i)

private
  suc-same : {k l : Nat} → suc k ≡ suc l → k ≡ l
  suc-same e = cong (λ { zero → zero ; (suc k) → k }) e

  place-same : (a b : Var n) → place a ≡ place b → a ≡ b
  place-same {suc n} (inl _) (inl _) e = refl
  place-same {suc n} (inl _) (inr _) ()
  place-same {suc n} (inr _) (inl _) ()
  place-same {suc n} (inr a) (inr b) e = cong inr (place-same a b (suc-same e))

  weaker : (k l : Nat) → suc k ≤ l → k ≤ l
  weaker zero    l       _ = tt
  weaker (suc k) (suc l) p = weaker k l p

  if-true : (k l : Nat) → k ≤ l → (k ≤ᵇ l) ≡ true
  if-true zero    l       _ = refl
  if-true (suc k) (suc l) p = if-true k l p

  if-false : (k l : Nat) → suc l ≤ k → (k ≤ᵇ l) ≡ false
  if-false (suc k) zero    _ = refl
  if-false (suc k) (suc l) p = if-false k l p

before : Var n → Var n → Bool
before a b = place a ≤ᵇ place b

insert : Var n → List (Var n) → List (Var n)
insert a []       = a ∷ []
insert a (b ∷ bs) = choose (before a b) (a ∷ b ∷ bs) (b ∷ insert a bs)

key : Question n → List (Var n)
key (pair a b)     = insert a (insert b [])
key (triple a b c) = insert a (insert b (insert c []))

------------------------------------------------------------------------
-- 1. The order of the members doesn't matter.

private
  goes-first : (a b : Var n) (bs : List (Var n)) → place a ≤ place b → insert a (b ∷ bs) ≡ a ∷ b ∷ bs
  goes-first a b bs p = cong (λ d → choose d (a ∷ b ∷ bs) (b ∷ insert a bs)) (if-true (place a) (place b) p)

  goes-later : (a b : Var n) (bs : List (Var n)) → suc (place b) ≤ place a → insert a (b ∷ bs) ≡ b ∷ insert a bs
  goes-later a b bs p = cong (λ d → choose d (a ∷ b ∷ bs) (b ∷ insert a bs)) (if-false (place a) (place b) p)

  compare : (a b : Var n) → (a ≡ b) ⊎ ((suc (place a) ≤ place b) ⊎ (suc (place b) ≤ place a))
  compare a b = by (before a b) (before b a) (tested (place a) (place b)) (tested (place b) (place a))
    where
    by : (d e : Bool) → Means (place a) (place b) d → Means (place b) (place a) e → (a ≡ b) ⊎ ((suc (place a) ≤ place b) ⊎ (suc (place b) ≤ place a))
    by true  true  p q = inl (place-same a b (both-ways (place a) (place b) p q))
    by true  false p q = inr (inl q)
    by false _     p q = inr (inr p)

  -- With a before b
  swap-less : (a b : Var n) (cs : List (Var n)) → suc (place a) ≤ place b → insert a (insert b cs) ≡ insert b (insert a cs)
  swap-less a b []       p = trans (goes-first a b [] (weaker (place a) (place b) p)) (sym (goes-later b a [] p))
  swap-less a b (c ∷ cs) p = by (before a c) (before b c) (tested (place a) (place c)) (tested (place b) (place c))
    where
    by : (d e : Bool) → Means (place a) (place c) d → Means (place b) (place c) e →
         insert a (choose e (b ∷ c ∷ cs) (c ∷ insert b cs)) ≡ insert b (choose d (a ∷ c ∷ cs) (c ∷ insert a cs))
    by true  true  q r = trans (goes-first a b (c ∷ cs) (weaker (place a) (place b) p)) (sym (trans (goes-later b a (c ∷ cs) p) (cong (a ∷_) (goes-first b c cs r))))
    by true  false q r = trans (goes-first a c (insert b cs) q) (sym (trans (goes-later b a (c ∷ cs) p) (cong (a ∷_) (goes-later b c cs r))))
    by false true  q r = ⊥-elim (never (place b) (≤-trans (suc (place b)) (suc (place c)) (place b) r (≤-trans (suc (place c)) (place a) (place b) q (weaker (place a) (place b) p))))
    by false false q r = trans (goes-later a c (insert b cs) q) (trans (cong (c ∷_) (swap-less a b cs p)) (sym (goes-later b c (insert a cs) r)))

insert-swap : (a b : Var n) (cs : List (Var n)) → insert a (insert b cs) ≡ insert b (insert a cs)
insert-swap a b cs = by (compare a b)
  where
  by : (a ≡ b) ⊎ ((suc (place a) ≤ place b) ⊎ (suc (place b) ≤ place a)) → insert a (insert b cs) ≡ insert b (insert a cs)
  by (inl refl)    = refl
  by (inr (inl p)) = swap-less a b cs p
  by (inr (inr p)) = sym (swap-less b a cs p)

alike-same-key : (q p : Question n) → Alike q p → key q ≡ key p
alike-same-key (pair _ _)     (pair _ _)     (inl e) = cong key e
alike-same-key (pair _ _)     (pair c d)     (inr e) = trans (cong key e) (insert-swap d c [])
alike-same-key (pair _ _)     (triple _ _ _) ()
alike-same-key (triple _ _ _) (pair _ _)     ()
alike-same-key (triple _ _ _) (triple _ _ _) (inl e)                         = cong key e
alike-same-key (triple a b c) (triple _ _ _) (inr (inl e))                   = trans (cong (insert a) (insert-swap b c [])) (cong key e)
alike-same-key (triple a b c) (triple _ _ _) (inr (inr (inl e)))             = trans (insert-swap a b (c ∷ [])) (cong key e)
alike-same-key (triple a b c) (triple _ _ _) (inr (inr (inr (inl e))))       = trans (insert-swap a b (c ∷ [])) (trans (cong (insert b) (insert-swap a c [])) (cong key e))
alike-same-key (triple a b c) (triple _ _ _) (inr (inr (inr (inr (inl e))))) = trans (cong (insert a) (insert-swap b c [])) (trans (insert-swap a c (b ∷ [])) (cong key e))
alike-same-key (triple a b c) (triple _ _ _) (inr (inr (inr (inr (inr e))))) =
  trans (insert-swap a b (c ∷ [])) (trans (cong (insert b) (insert-swap a c [])) (trans (insert-swap b c (a ∷ [])) (cong key e)))

------------------------------------------------------------------------
-- 2. What doesn't depend on the order depends on the key only.

private
  Sorted₂ : (Var n → Var n → Set) → List (Var n) → Set
  Sorted₂ {n} P xs = Σ (Var n) λ x → Σ (Var n) λ y → (xs ≡ x ∷ y ∷ []) × P x y

  Sorted₃ : (Var n → Var n → Var n → Set) → List (Var n) → Set
  Sorted₃ {n} P xs = Σ (Var n) λ x → Σ (Var n) λ y → Σ (Var n) λ z → (xs ≡ x ∷ y ∷ z ∷ []) × P x y z

  sorted₂ : (P : Var n → Var n → Set) → ((a b : Var n) → P a b → P b a) → (a b : Var n) → P a b → Sorted₂ P (key (pair a b))
  sorted₂ P s a b p = by (before a b)
    where
    by : (d : Bool) → Sorted₂ P (choose d (a ∷ b ∷ []) (b ∷ a ∷ []))
    by true  = a , b , refl , p
    by false = b , a , refl , s a b p

  sorted₃ : (P : Var n → Var n → Var n → Set) → ((a b c : Var n) → P a b c → P b a c) → ((a b c : Var n) → P a b c → P a c b) →
            (a b c : Var n) → P a b c → Sorted₃ P (key (triple a b c))
  sorted₃ {n} P s r a b c p = by (before b c)
    where
    put : (x y : Var n) → P a x y → Sorted₃ P (insert a (x ∷ y ∷ []))
    put x y p = at-first (before a x)
      where
      at-second : (d : Bool) → Sorted₃ P (x ∷ choose d (a ∷ y ∷ []) (y ∷ a ∷ []))
      at-second true  = x , a , y , refl , s a x y p
      at-second false = x , y , a , refl , r x a y (s a x y p)
      at-first : (d : Bool) → Sorted₃ P (choose d (a ∷ x ∷ y ∷ []) (x ∷ insert a (y ∷ [])))
      at-first true  = a , x , y , refl , p
      at-first false = at-second (before a y)
    by : (d : Bool) → Sorted₃ P (insert a (choose d (b ∷ c ∷ []) (c ∷ b ∷ [])))
    by true  = put b c p
    by false = put c b (r a b c p)

  first-of : A → List A → A
  first-of a []      = a
  first-of _ (x ∷ _) = x

  rest-of : List A → List A
  rest-of []       = []
  rest-of (_ ∷ xs) = xs

  same-first : {x y : A} {xs ys : List A} → x ∷ xs ≡ y ∷ ys → x ≡ y
  same-first {x = x} e = cong (first-of x) e

  same-rest : {x y : A} {xs ys : List A} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
  same-rest e = cong rest-of e

  no-list : {x : A} {xs : List A} → x ∷ xs ≡ [] → ⊥
  no-list ()

-- If f gives the same for each two orders, then so for each two questions with one key.
by-key₃ : (f : Var n → Var n → Var n → A) → ((a b c : Var n) → f b a c ≡ f a b c) → ((a b c : Var n) → f a c b ≡ f a b c) →
          (a b c a′ b′ c′ : Var n) → key (triple a b c) ≡ key (triple a′ b′ c′) → f a b c ≡ f a′ b′ c′
by-key₃ f s r a b c a′ b′ c′ e =
  let x , y , z , k , p = sorted₃ (λ x y z → f x y z ≡ f a b c) (λ x y z p → trans (s x y z) p) (λ x y z p → trans (r x y z) p) a b c refl
      x′ , y′ , z′ , l , q = sorted₃ (λ x y z → f x y z ≡ f a′ b′ c′) (λ x y z p → trans (s x y z) p) (λ x y z p → trans (r x y z) p) a′ b′ c′ refl
      m = trans (sym k) (trans e l)
  in trans (sym p) (trans (equal (same-first m) (same-first (same-rest m)) (same-first (same-rest (same-rest m)))) q)
  where
  equal : {x y z x′ y′ z′ : Var _} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
  equal refl refl refl = refl

same-key-alike : (q p : Question n) → key q ≡ key p → Alike q p
same-key-alike (pair a b) (pair c d) e =
  let x , y , k , p = sorted₂ (λ x y → Alike (pair a b) (pair x y)) (turn a b) a b (inl refl)
      x′ , y′ , l , q = sorted₂ (λ x y → (z w : Var _) → Alike (pair z w) (pair x y) → Alike (pair z w) (pair c d)) (λ x y h z w g → h z w (turn z w y x g)) c d (λ _ _ g → g)
      m = trans (sym k) (trans e l)
  in q a b (subst (λ y → Alike (pair a b) (pair x′ y)) (same-first (same-rest m)) (subst (λ x → Alike (pair a b) (pair x y)) (same-first m) p))
  where
  turn : (a b x y : Var _) → Alike (pair a b) (pair x y) → Alike (pair a b) (pair y x)
  turn a b x y (inl e) = inr e
  turn a b x y (inr e) = inl e
same-key-alike (triple a b c) (triple a′ b′ c′) e =
  let x , y , z , k , p = sorted₃ (λ x y z → Alike (triple a b c) (triple x y z)) (λ _ _ _ → swap) (λ _ _ _ → turn) a b c (inl refl)
      x′ , y′ , z′ , l , q = sorted₃ (λ x y z → Alike (triple a b c) (triple x y z) → Alike (triple a b c) (triple a′ b′ c′)) (λ _ _ _ h g → h (swap g)) (λ _ _ _ h g → h (turn g)) a′ b′ c′ (λ g → g)
      m = trans (sym k) (trans e l)
  in q (there (same-first m) (same-first (same-rest m)) (same-first (same-rest (same-rest m))) p)
  where
  there : {x y z x′ y′ z′ : Var _} → x ≡ x′ → y ≡ y′ → z ≡ z′ → Alike (triple a b c) (triple x y z) → Alike (triple a b c) (triple x′ y′ z′)
  there refl refl refl g = g
  first-two last-two : Question _ → Question _
  first-two (pair a b)     = pair a b
  first-two (triple a b c) = triple b a c
  last-two (pair a b)      = pair a b
  last-two (triple a b c)  = triple a c b
  swap : {a b c x y z : Var _} → Alike (triple a b c) (triple x y z) → Alike (triple a b c) (triple y x z)
  swap (inl e)                         = inr (inr (inl (cong first-two e)))
  swap (inr (inl e))                   = inr (inr (inr (inr (inl (cong first-two e)))))
  swap (inr (inr (inl e)))             = inl (cong first-two e)
  swap (inr (inr (inr (inl e))))       = inr (inr (inr (inr (inr (cong first-two e)))))
  swap (inr (inr (inr (inr (inl e))))) = inr (inl (cong first-two e))
  swap (inr (inr (inr (inr (inr e))))) = inr (inr (inr (inl (cong first-two e))))
  turn : {a b c x y z : Var _} → Alike (triple a b c) (triple x y z) → Alike (triple a b c) (triple x z y)
  turn (inl e)                         = inr (inl (cong last-two e))
  turn (inr (inl e))                   = inl (cong last-two e)
  turn (inr (inr (inl e)))             = inr (inr (inr (inl (cong last-two e))))
  turn (inr (inr (inr (inl e))))       = inr (inr (inl (cong last-two e)))
  turn (inr (inr (inr (inr (inl e))))) = inr (inr (inr (inr (inr (cong last-two e)))))
  turn (inr (inr (inr (inr (inr e))))) = inr (inr (inr (inr (inl (cong last-two e)))))
same-key-alike (pair a b) (triple a′ b′ c′) e =
  let _ , _ , k , _ = sorted₂ (λ _ _ → ⊤) (λ _ _ _ → tt) a b tt
      _ , _ , _ , l , _ = sorted₃ (λ _ _ _ → ⊤) (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) a′ b′ c′ tt
  in no-list (sym (same-rest (same-rest (trans (sym k) (trans e l)))))
same-key-alike (triple a b c) (pair a′ b′) e =
  let _ , _ , k , _ = sorted₂ (λ _ _ → ⊤) (λ _ _ _ → tt) a′ b′ tt
      _ , _ , _ , l , _ = sorted₃ (λ _ _ _ → ⊤) (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) a b c tt
  in no-list (same-rest (same-rest (trans (sym l) (trans e k))))

key-is-alike : (q p : Question n) → Alike q p ⇔ (key q ≡ key p)
key-is-alike q p = alike-same-key q p , same-key-alike q p
