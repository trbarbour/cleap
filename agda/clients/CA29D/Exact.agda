{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29D, the theorems, for any members that each show finitely many things. The members
-- are added one after the other. The new one brings what it shows, less what it has in common
-- with all earlier ones together. That is at least what it shares with its parent, and at most
-- what it shares with each of them added up. No tuple is counted over all members.
module CA29D.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (Sum ; # ; _⊕_ ; arrange ; reflexive ; +-mono ; +-comm ; +-assoc ; +-zero ; ≤-cancel ; +-cancel ; never ; more)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (Once ; size ; size-same ; inl≢inr ; inr-same)
open import CA23S.Lists using (no-longer)
open import CA28P.Lists using (Listing ; united ; either-and-both ; as-long)
open import CA29D.Forest

private variable
  n : Nat

------------------------------------------------------------------------
-- 1. Lists without repeats

module _ {A : Set} (d : Discrete A) where

  member? : (a : A) (xs : List A) → (a ∈ xs) ⊎ (a ∈ xs → ⊥)
  member? a []       = inr λ ()
  member? a (x ∷ xs) = by (d x a) (member? a xs)
    where
    by : Dec (x ≡ a) → (a ∈ xs) ⊎ (a ∈ xs → ⊥) → (a ∈ (x ∷ xs)) ⊎ (a ∈ (x ∷ xs) → ⊥)
    by (yes e) _       = inl (inl e)
    by (no _)  (inl m) = inl (inr m)
    by (no k)  (inr o) = inr λ { (inl e) → k e ; (inr m) → o m }

  one-more : (x : A) (xs : List A) → (x ∈ xs → ⊥) → Once xs → Once (x ∷ xs)
  one-more x xs k o a (inl p) (inl q) = cong inl (unique d p q)
  one-more x xs k o a (inl p) (inr m) = ⊥-elim (k (subst (_∈ xs) (sym p) m))
  one-more x xs k o a (inr m) (inl p) = ⊥-elim (k (subst (_∈ xs) (sym p) m))
  one-more x xs k o a (inr m) (inr l) = cong inr (o a m l)

  -- A list of what two lists have in common
  in-common : {P Q : A → Set} (xs ys : List A) → Listing d P xs → Listing d Q ys → Σ (List A) (Listing d (λ a → P a × Q a))
  in-common {P} {Q} xs ys (o , h) (_ , k) = fst (sifted xs o) , fst (snd (sifted xs o))
    , λ a → (λ m → let l , r = fst (snd (snd (sifted xs o)) a) m in fst (h a) l , fst (k a) r) , λ (p , q) → snd (snd (snd (sifted xs o)) a) (snd (h a) p , snd (k a) q)
    where
    sifted : (xs : List A) → Once xs → Σ (List A) (λ zs → Once zs × ((a : A) → a ∈ zs ⇔ ((a ∈ xs) × (a ∈ ys))))
    sifted []       o = [] , (λ a ()) , λ a → (λ ()) , λ { (() , _) }
    sifted (x ∷ xs) o = by (member? x ys)
      where
      S = sifted xs (λ a l m → inr-same (o a (inr l) (inr m)))
      zs = fst S
      e = snd (snd S)
      by : (x ∈ ys) ⊎ (x ∈ ys → ⊥) → Σ (List A) (λ zs → Once zs × ((a : A) → a ∈ zs ⇔ ((a ∈ (x ∷ xs)) × (a ∈ ys))))
      by (inl m) = (x ∷ zs) , one-more x zs (λ l → inl≢inr (o x (inl refl) (inr (fst (fst (e x) l))))) (fst (snd S))
        , λ a → (λ { (inl p) → inl p , subst (_∈ ys) p m ; (inr l) → let u , v = fst (e a) l in inr u , v }) , λ { (inl p , v) → inl p ; (inr u , v) → inr (snd (e a) (u , v)) }
      by (inr k) = zs , fst (snd S)
        , λ a → (λ l → let u , v = fst (e a) l in inr u , v) , λ { (inl p , v) → ⊥-elim (k (subst (_∈ ys) (sym p) v)) ; (inr u , v) → snd (e a) (u , v) }

  listing-as : {P Q : A → Set} (xs : List A) → ((a : A) → P a ⇔ Q a) → Listing d P xs → Listing d Q xs
  listing-as xs e (o , h) = o , λ a → (λ m → fst (e a) (fst (h a) m)) , λ q → snd (h a) (snd (e a) q)

  -- If one list lies inside another and is as long, nothing of the other is missing.
  nothing-missing : (xs ys : List A) → Once xs → ((a : A) → a ∈ xs → a ∈ ys) → size ys ≤ size xs → (a : A) → a ∈ ys → a ∈ xs
  nothing-missing xs ys o i l a m = by (member? a xs)
    where
    by : (a ∈ xs) ⊎ (a ∈ xs → ⊥) → a ∈ xs
    by (inl k) = k
    by (inr k) = ⊥-elim (never (size xs) (≤-trans (suc (size xs)) (size ys) (size xs) (no-longer (a ∷ xs) ys (one-more a xs k o) (λ { b (inl p) → subst (_∈ ys) p m ; b (inr l) → i b l })) l))

  empty-size : (xs : List A) → ((a : A) → a ∈ xs → ⊥) → size xs ≡ 0
  empty-size []       h = refl
  empty-size (x ∷ xs) h = ⊥-elim (h x (inl refl))

  size-empty : (xs : List A) → size xs ≡ 0 → (a : A) → a ∈ xs → ⊥
  size-empty []       e a ()
  size-empty (x ∷ xs) ()

private
  sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sums refl refl = refl

  right-up : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  right-up a b c l = +-mono a a b c (≤-refl a) l

  left-up : (a b c : Nat) → a ≤ b → a + c ≤ b + c
  left-up a b c l = +-mono a b c c l (≤-refl c)

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  drop-right : (a b c : Nat) → a + c ≤ b + c → a ≤ b
  drop-right a b c l = ≤-cancel c a b (subst (_≤ c + b) (+-comm a c) (subst (a + c ≤_) (+-comm b c) l))

------------------------------------------------------------------------
-- 2. The members. Each shows some things, which can be listed, and has a number. `meet` makes
-- a member that shows what two of them have in common.

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number

  -- At least one member shows it.
  Some : Family X n → A → Set
  Some {zero}  _        a = ⊥
  Some {suc n} (xs , x) a = Some xs a ⊎ Shows x a

  some-at : (xs : Family X n) (a : A) → Some xs a ⇔ Σ (Var n) (λ i → Shows (at xs i) a)
  some-at {zero}  xs       a = (λ ()) , λ { (() , _) }
  some-at {suc n} (xs , x) a = (λ { (inl s) → let i , p = fst (some-at xs a) s in inr i , p ; (inr p) → inl tt , p })
                             , λ { (inl _ , p) → inr p ; (inr i , p) → inl (snd (some-at xs a) (i , p)) }

  union : (xs : Family X n) → Σ (List A) (Listing d (Some xs))
  union {zero}  _        = [] , (λ a ()) , λ a → (λ ()) , λ ()
  union {suc n} (xs , x) = united d (fst (union xs)) (fst (listed x)) (snd (union xs)) (snd (listed x))

  shows? : (x : X) (a : A) → Shows x a ⊎ (Shows x a → ⊥)
  shows? x a = by (member? d a (fst (listed x)))
    where
    by : (a ∈ fst (listed x)) ⊎ (a ∈ fst (listed x) → ⊥) → Shows x a ⊎ (Shows x a → ⊥)
    by (inl m) = inl (fst (snd (snd (listed x)) a) m)
    by (inr k) = inr λ p → k (snd (snd (snd (listed x)) a) p)

  -- What a member has in common with all of a family
  shared : (xs : Family X n) (x : X) → Σ (List A) (Listing d (λ a → Some xs a × Shows x a))
  shared xs x = in-common d (fst (union xs)) (fst (listed x)) (snd (union xs)) (snd (listed x))

  -- One member more: it brings all but what is shared.
  one-step : (xs : Family X n) (x : X) (us : List A) → Listing d (Some {suc n} (xs , x)) us → size us + size (fst (shared xs x)) ≡ size (fst (union xs)) + number x
  one-step xs x us U = trans (either-and-both d (fst (union xs)) (fst (listed x)) us (fst (shared xs x)) (snd (union xs)) (snd (listed x)) U (snd (shared xs x)))
    (cong (size (fst (union xs)) +_) (number-right x (fst (listed x)) (snd (listed x))))

  no-members : (us : List A) → Listing d (Some {zero} tt) us → size us ≡ 0
  no-members us (_ , h) = empty-size d us λ a m → fst (h a) m

  met : (x y : X) → size (fst (listed (meet x y))) ≡ number (meet x y)
  met x y = number-right (meet x y) (fst (listed (meet x y))) (snd (listed (meet x y)))

  --------------------------------------------------------------------
  -- 3. The upper limit

  inside : (o : Maybe (Var n)) (xs : Family X n) (x : X) → with-parent o xs x ≤ size (fst (shared xs x))
  inside nothing  xs x = tt
  inside (just i) xs x = subst (_≤ size (fst (shared xs x))) (met (at xs i) x) (no-longer (fst L) (fst (shared xs x)) (fst (snd L)) λ a m →
      let p , q = fst (meet-exact (at xs i) x a) (fst (snd (snd L) a) m) in snd (snd (snd (shared xs x)) a) (snd (some-at xs a) (i , p) , q))
    where L = listed (meet (at xs i) x)

  private
    turn : (u e k s x : Nat) → u + k ≡ s + x → u + (e + k) ≡ (s + e) + x
    turn u e k s x q = trans (arrange (u ∷ e ∷ k ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl) (trans (cong (e +_) q) (arrange (s ∷ e ∷ x ∷ []) (# 1 ⊕ (# 0 ⊕ # 2)) ((# 0 ⊕ # 1) ⊕ # 2) refl))

  -- union + edges ≤ members, for every forest
  upper : (F : Forest n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → size us + edges F xs ≤ singles xs
  upper {zero}  _       _        us U = subst (λ k → k + 0 ≤ 0) (sym (no-members us U)) tt
  upper {suc n} (F , o) (xs , x) us U =
    ≤-trans (size us + (edges F xs + with-parent o xs x)) (size us + (edges F xs + K)) (singles xs + number x)
      (right-up (size us) (edges F xs + with-parent o xs x) (edges F xs + K) (right-up (edges F xs) (with-parent o xs x) K (inside o xs x)))
      (subst (_≤ singles xs + number x) (sym (turn (size us) (edges F xs) K (size (fst (union xs))) (number x) (one-step xs x us U)))
        (left-up (size (fst (union xs)) + edges F xs) (singles xs) (number x) (upper F xs (fst (union xs)) (snd (union xs)))))
    where K = size (fst (shared xs x))

  --------------------------------------------------------------------
  -- 4. The lower limit

  private
    size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
    size-++ []       ys = refl
    size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  -- What is shared with one member more: two lists, and what both of them have
  split-shared : (xs : Family X n) (y x : X) → Σ (List A) λ ms → Listing d (λ a → (Some xs a × Shows x a) × Shows (meet y x) a) ms
               × (size (fst (shared {suc n} (xs , y) x)) + size ms ≡ size (fst (shared xs x)) + number (meet y x))
  split-shared {n} xs y x = fst M , snd M , trans (either-and-both d (fst (shared xs x)) (fst L) (fst (shared {suc n} (xs , y) x)) (fst M) (snd (shared xs x)) (snd L)
      (listing-as d (fst (shared {suc n} (xs , y) x)) apart (snd (shared {suc n} (xs , y) x))) (snd M)) (cong (size (fst (shared xs x)) +_) (met y x))
    where
    L = listed (meet y x)
    M = in-common d (fst (shared xs x)) (fst L) (snd (shared xs x)) (snd L)
    apart : (a : A) → ((Some xs a ⊎ Shows y a) × Shows x a) ⇔ ((Some xs a × Shows x a) ⊎ Shows (meet y x) a)
    apart a = (λ { (inl s , q) → inl (s , q) ; (inr p , q) → inr (snd (meet-exact y x a) (p , q)) })
            , λ { (inl (s , q)) → inl s , q ; (inr m) → let p , q = fst (meet-exact y x a) m in inr p , q }

  spread : (xs : Family X n) (x : X) → size (fst (shared xs x)) ≤ with-each xs x
  spread {zero}  xs       x = reflexive (empty-size d (fst (shared {zero} xs x)) λ a m → fst (fst (snd (snd (shared {zero} xs x)) a) m))
  spread {suc n} (xs , y) x = ≤-trans K (size (fst (shared xs x)) + number (meet y x)) (with-each xs x + number (meet y x))
      (subst (K ≤_) (snd (snd S)) (subst (K ≤_) (+-comm (size (fst S)) K) (more (size (fst S)) K)))
      (left-up (size (fst (shared xs x))) (with-each xs x) (number (meet y x)) (spread xs x))
    where
    S = split-shared xs y x
    K = size (fst (shared {suc n} (xs , y) x))

  -- members ≤ union + all pairs
  lower : (xs : Family X n) (us : List A) → Listing d (Some xs) us → singles xs ≤ size us + pairs xs
  lower {zero}  _        us U = tt
  lower {suc n} (xs , x) us U =
    ≤-trans (singles xs + number x) (size us + (pairs xs + K)) (size us + (pairs xs + with-each xs x))
      (subst (singles xs + number x ≤_) (sym (turn (size us) (pairs xs) K (size (fst (union xs))) (number x) (one-step xs x us U)))
        (left-up (singles xs) (size (fst (union xs)) + pairs xs) (number x) (lower xs (fst (union xs)) (snd (union xs)))))
      (right-up (size us) (pairs xs + K) (pairs xs + with-each xs x) (right-up (pairs xs) K (with-each xs x) (spread xs x)))
    where K = size (fst (shared xs x))

  --------------------------------------------------------------------
  -- 5. The two computed limits

  between : (F : Forest n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → (at-least xs ≤ size us) × (size us ≤ at-most F xs)
  between F xs us U = less (singles xs) (pairs xs) (size us) (lower xs us U) , room (size us) (edges F xs) (singles xs) (upper F xs us U)
    where
    less : (s p u : Nat) → s ≤ u + p → (s - p) ≤ u
    less s       zero    u l = subst (s ≤_) (+-zero u) l
    less zero    (suc p) u l = tt
    less (suc s) (suc p) u l = less s p u (subst (suc s ≤_) (arrange (u ∷ p ∷ 1 ∷ []) (# 0 ⊕ (# 2 ⊕ # 1)) (# 2 ⊕ (# 0 ⊕ # 1)) refl) l)
    room : (u e s : Nat) → u + e ≤ s → u ≤ (s - e)
    room u zero    s       l = subst (_≤ s) (+-zero u) l
    room u (suc e) zero    l = ⊥-elim (subst (_≤ 0) (arrange (u ∷ e ∷ 1 ∷ []) (# 0 ⊕ (# 2 ⊕ # 1)) (# 2 ⊕ (# 0 ⊕ # 1)) refl) l)
    room u (suc e) (suc s) l = room u e s (subst (_≤ suc s) (arrange (u ∷ e ∷ 1 ∷ []) (# 0 ⊕ (# 2 ⊕ # 1)) (# 2 ⊕ (# 0 ⊕ # 1)) refl) l)

  --------------------------------------------------------------------
  -- 6. When the upper limit is reached. Everything that a new member shares with the earlier
  -- ones, it shares with its parent.

  By : Maybe (Var n) → Family X n → A → Set
  By nothing  xs a = ⊥
  By (just i) xs a = Shows (at xs i) a

  Tied : Forest n → Family X n → A → Set
  Tied {zero}  _       _        a = ⊤
  Tied {suc n} (F , o) (xs , x) a = Tied F xs a × (Some xs a → Shows x a → By o xs a)

  parent-has-all : (o : Maybe (Var n)) (xs : Family X n) (x : X) → ((a : A) → Some xs a → Shows x a → By o xs a) → with-parent o xs x ≡ size (fst (shared xs x))
  parent-has-all nothing  xs x h = sym (empty-size d (fst (shared xs x)) λ a m → let s , p = fst (snd (snd (shared xs x)) a) m in h a s p)
  parent-has-all (just i) xs x h = trans (sym (met (at xs i) x)) (as-long d (fst L) (fst (shared xs x)) (snd L) (snd (shared xs x)) λ a →
      (λ m → let p , q = fst (meet-exact (at xs i) x a) m in snd (some-at xs a) (i , p) , q) , λ (s , q) → snd (meet-exact (at xs i) x a) (h a s q , q))
    where L = listed (meet (at xs i) x)

  parent-had-all : (o : Maybe (Var n)) (xs : Family X n) (x : X) → size (fst (shared xs x)) ≤ with-parent o xs x → (a : A) → Some xs a → Shows x a → By o xs a
  parent-had-all nothing  xs x l a s p = size-empty d (fst (shared xs x)) (both-ways (size (fst (shared xs x))) 0 l tt) a (snd (snd (snd (shared xs x)) a) (s , p))
  parent-had-all (just i) xs x l a s p = fst (fst (meet-exact (at xs i) x a) (fst (snd (snd L) a)
      (nothing-missing d (fst L) (fst (shared xs x)) (fst (snd L)) into (subst (size (fst (shared xs x)) ≤_) (sym (met (at xs i) x)) l) a (snd (snd (snd (shared xs x)) a) (s , p)))))
    where
    L = listed (meet (at xs i) x)
    into : (b : A) → b ∈ fst L → b ∈ fst (shared xs x)
    into b m = let p , q = fst (meet-exact (at xs i) x b) (fst (snd (snd L) b) m) in snd (snd (snd (shared xs x)) b) (snd (some-at xs b) (i , p) , q)

  upper-reached : (F : Forest n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Tied F xs a) → size us + edges F xs ≡ singles xs
  upper-reached {zero}  _       _        us U h = trans (+-zero (size us)) (no-members us U)
  upper-reached {suc n} (F , o) (xs , x) us U h =
    trans (cong (λ k → size us + (edges F xs + k)) (parent-has-all o xs x (λ a → snd (h a))))
    (trans (turn (size us) (edges F xs) K (size (fst (union xs))) (number x) (one-step xs x us U)) (cong (_+ number x) (upper-reached F xs (fst (union xs)) (snd (union xs)) (λ a → fst (h a)))))
    where K = size (fst (shared xs x))

  upper-tied : (F : Forest n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → size us + edges F xs ≡ singles xs → (a : A) → Tied F xs a
  upper-tied {zero}  _       _        us U q a = tt
  upper-tied {suc n} (F , o) (xs , x) us U q a = upper-tied F xs V (snd (union xs)) earlier a , parent-had-all o xs x parent a
    where
    V = fst (union xs)
    K = size (fst (shared xs x))
    E = edges F xs
    e = with-parent o xs x
    whole : size us + (E + K) ≡ (size V + E) + number x
    whole = turn (size us) E K (size V) (number x) (one-step xs x us U)
    IH = upper F xs V (snd (union xs))
    parent : K ≤ e
    parent = ≤-cancel E K e (≤-cancel (size us) (E + K) (E + e) (subst (_≤ size us + (E + e)) (sym whole) (subst (size V + E + number x ≤_) (sym q) (left-up (size V + E) (singles xs) (number x) IH))))
    earlier : size V + E ≡ singles xs
    earlier = both-ways (size V + E) (singles xs) IH (drop-right (singles xs) (size V + E) (number x)
      (subst (singles xs + number x ≤_) whole (subst (_≤ size us + (E + K)) q (right-up (size us) (E + e) (E + K) (right-up E e K (inside o xs x))))))

  --------------------------------------------------------------------
  -- 7. When the lower limit is reached: nothing is shown by three members

  Lone : Family X n → X → A → Set
  Lone {zero}  _        x a = ⊤
  Lone {suc n} (xs , y) x a = Lone xs x a × (Some xs a → Shows y a → Shows x a → ⊥)

  Rare : Family X n → A → Set
  Rare {zero}  _        a = ⊤
  Rare {suc n} (xs , x) a = Rare xs a × Lone xs x a

  spread-reached : (xs : Family X n) (x : X) → ((a : A) → Lone xs x a) → size (fst (shared xs x)) ≡ with-each xs x
  spread-reached {zero}  xs       x h = empty-size d (fst (shared {zero} xs x)) λ a m → fst (fst (snd (snd (shared {zero} xs x)) a) m)
  spread-reached {suc n} (xs , y) x h = trans (sym (+-zero K)) (trans (cong (K +_) (sym none)) (trans (snd (snd S)) (cong (_+ number (meet y x)) (spread-reached xs x (λ a → fst (h a))))))
    where
    S = split-shared xs y x
    K = size (fst (shared {suc n} (xs , y) x))
    none : size (fst S) ≡ 0
    none = empty-size d (fst S) λ a m → let (s , q) , r = fst (snd (fst (snd S)) a) m in snd (h a) s (fst (fst (meet-exact y x a) r)) q

  spread-lone : (xs : Family X n) (x : X) → with-each xs x ≤ size (fst (shared xs x)) → (a : A) → Lone xs x a
  spread-lone {zero}  xs       x l a = tt
  spread-lone {suc n} (xs , y) x l a = spread-lone xs x earlier a , λ s p q → size-empty d (fst S) none a (snd (snd (fst (snd S)) a) ((s , q) , snd (meet-exact y x a) (p , q)))
    where
    S = split-shared xs y x
    K = size (fst (shared {suc n} (xs , y) x))
    k = size (fst (shared xs x))
    m = number (meet y x)
    tight : K + size (fst S) ≤ K + 0
    tight = subst (_≤ K + 0) (sym (snd (snd S))) (subst (k + m ≤_) (sym (+-zero K)) (≤-trans (k + m) (with-each xs x + m) K (left-up k (with-each xs x) m (spread xs x)) l))
    none : size (fst S) ≡ 0
    none = both-ways (size (fst S)) 0 (≤-cancel K (size (fst S)) 0 tight) tt
    earlier : with-each xs x ≤ k
    earlier = drop-right (with-each xs x) k m (≤-trans (with-each xs x + m) K (k + m) l (subst (K ≤_) (snd (snd S)) (subst (K ≤_) (+-comm (size (fst S)) K) (more (size (fst S)) K))))

  lower-reached : (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Rare xs a) → singles xs ≡ size us + pairs xs
  lower-reached {zero}  _        us U h = sym (trans (+-zero (size us)) (no-members us U))
  lower-reached {suc n} (xs , x) us U h = trans (cong (_+ number x) (lower-reached xs (fst (union xs)) (snd (union xs)) (λ a → fst (h a))))
    (trans (sym (turn (size us) (pairs xs) K (size (fst (union xs))) (number x) (one-step xs x us U))) (cong (λ k → size us + (pairs xs + k)) (spread-reached xs x (λ a → snd (h a)))))
    where K = size (fst (shared xs x))

  lower-rare : (xs : Family X n) (us : List A) → Listing d (Some xs) us → singles xs ≡ size us + pairs xs → (a : A) → Rare xs a
  lower-rare {zero}  _        us U q a = tt
  lower-rare {suc n} (xs , x) us U q a = lower-rare xs V (snd (union xs)) earlier a , spread-lone xs x tight a
    where
    V = fst (union xs)
    K = size (fst (shared xs x))
    P = pairs xs
    w = with-each xs x
    whole : size us + (P + K) ≡ (size V + P) + number x
    whole = turn (size us) P K (size V) (number x) (one-step xs x us U)
    IH = lower xs V (snd (union xs))
    tight : w ≤ K
    tight = ≤-cancel P w K (≤-cancel (size us) (P + w) (P + K) (subst (size us + (P + w) ≤_) (sym whole) (subst (_≤ size V + P + number x) q (left-up (singles xs) (size V + P) (number x) IH))))
    earlier : singles xs ≡ size V + P
    earlier = both-ways (singles xs) (size V + P) IH (drop-right (size V + P) (singles xs) (number x)
      (subst (_≤ singles xs + number x) whole (subst (size us + (P + K) ≤_) (sym q) (right-up (size us) (P + K) (P + w) (right-up P K w (spread xs x))))))

  --------------------------------------------------------------------
  -- 8. The two conditions in terms of the members, whatever their order

  -- Child and parent
  Edge : Forest n → Var n → Var n → Set
  Edge {suc n} (F , o) (inl _) (inl _) = ⊥
  Edge {suc n} (F , o) (inl _) (inr i) = o ≡ just i
  Edge {suc n} (F , o) (inr _) (inl _) = ⊥
  Edge {suc n} (F , o) (inr k) (inr i) = Edge F k i

  -- The members that show `a` are connected: they can't be coloured with two colours so that
  -- every edge between two of them has one colour, unless all have the same.
  Connected : Forest n → Family X n → A → Set
  Connected {n} F xs a = (colour : Var n → Bool) → ((k i : Var n) → Edge F k i → Shows (at xs k) a → Shows (at xs i) a → colour k ≡ colour i)
                       → (k i : Var n) → Shows (at xs k) a → Shows (at xs i) a → colour k ≡ colour i

  tied-connected : (F : Forest n) (xs : Family X n) (a : A) → Tied F xs a → Connected F xs a
  tied-connected {suc n} (F , o) (xs , x) a (h , t) colour e = go
    where
    old : (k i : Var n) → Shows (at xs k) a → Shows (at xs i) a → colour (inr k) ≡ colour (inr i)
    old = tied-connected F xs a h (λ k → colour (inr k)) (λ k i → e (inr k) (inr i))
    new : (o′ : Maybe (Var n)) → o ≡ o′ → By o′ xs a → (i : Var n) → Shows x a → Shows (at xs i) a → colour (inl tt) ≡ colour (inr i)
    new nothing  q ()
    new (just k) q b i p s = trans (e (inl tt) (inr k) q p b) (old k i b s)
    go : (k i : Var (suc n)) → Shows (at {n = suc n} (xs , x) k) a → Shows (at {n = suc n} (xs , x) i) a → colour k ≡ colour i
    go (inl _) (inl _) p q = refl
    go (inl _) (inr i) p q = new o refl (t (snd (some-at xs a) (i , q)) p) i p q
    go (inr k) (inl _) p q = sym (new o refl (t (snd (some-at xs a) (k , p)) q) k q p)
    go (inr k) (inr i) p q = old k i p q

  private
    -- A colouring of the earlier members goes on to the new one with the colour of its parent.
    extended : (Var n → Bool) → Var (suc n) → Maybe (Var n) → Bool
    extended colour (inr k) _        = colour k
    extended colour (inl _) nothing  = true
    extended colour (inl _) (just i) = colour i

    -- The new one alone in its colour
    newest : Var (suc n) → Bool
    newest (inl _) = true
    newest (inr _) = false

    true≢false : true ≡ false → ⊥
    true≢false e = subst (λ { true → ⊤ ; false → ⊥ }) e tt

    just-same : {i j : Var n} → just i ≡ just j → i ≡ j
    just-same {i = i} = cong (λ { (just k) → k ; nothing → i })

    just≢nothing : {i : Var n} → just i ≡ nothing → ⊥
    just≢nothing e = subst (λ { (just _) → ⊤ ; nothing → ⊥ }) e tt

  connected-tied : (F : Forest n) (xs : Family X n) (a : A) → Connected F xs a → Tied F xs a
  connected-tied {zero}  F       xs       a c = tt
  connected-tied {suc n} (F , o) (xs , x) a c = connected-tied F xs a earlier , λ s p → let i , q = fst (some-at xs a) s in parent o refl i p q
    where
    all : Family X (suc n)
    all = xs , x
    earlier : Connected F xs a
    earlier colour e k i = c (λ v → extended colour v o) edge (inr k) (inr i)
      where
      edge : (k i : Var (suc n)) → Edge {suc n} (F , o) k i → Shows (at all k) a → Shows (at all i) a → extended colour k o ≡ extended colour i o
      edge (inl _) (inl _) ()
      edge (inl _) (inr i) q _ _ = cong (extended colour (inl tt)) q
      edge (inr _) (inl _) ()
      edge (inr k) (inr i) q p s = e k i q p s
    alone : ((i : Var n) → o ≡ just i → Shows (at xs i) a → ⊥) → (i : Var n) → Shows x a → Shows (at xs i) a → ⊥
    alone h i p s = true≢false (c newest edge (inl tt) (inr i) p s)
      where
      edge : (k i : Var (suc n)) → Edge {suc n} (F , o) k i → Shows (at all k) a → Shows (at all i) a → newest k ≡ newest i
      edge (inl _) (inl _) ()
      edge (inl _) (inr i) q _ s = ⊥-elim (h i q s)
      edge (inr _) (inl _) ()
      edge (inr k) (inr i) _ _ _ = refl
    parent : (o′ : Maybe (Var n)) → o ≡ o′ → (i : Var n) → Shows x a → Shows (at xs i) a → By o′ xs a
    parent nothing  q i p s = alone (λ j r _ → just≢nothing (trans (sym r) q)) i p s
    parent (just j) q i p s = by (shows? (at xs j) a)
      where
      by : Shows (at xs j) a ⊎ (Shows (at xs j) a → ⊥) → Shows (at xs j) a
      by (inl m) = m
      by (inr k) = ⊥-elim (alone (λ l r t → k (subst (λ v → Shows (at xs v) a) (just-same (trans (sym r) q)) t)) i p s)

  -- Of any three members that show `a`, two are the same one.
  Two : Family X n → A → Set
  Two {n} xs a = (i j k : Var n) → Shows (at xs i) a → Shows (at xs j) a → Shows (at xs k) a → (i ≡ j) ⊎ ((j ≡ k) ⊎ (i ≡ k))

  private
    One : Family X n → A → Set
    One {n} xs a = (i k : Var n) → Shows (at xs i) a → Shows (at xs k) a → i ≡ k

    lone-one : (xs : Family X n) (x : X) (a : A) → Lone xs x a → Shows x a → One xs a
    lone-one {suc n} (xs , y) x a (l , h) r (inl _) (inl _) p q = refl
    lone-one {suc n} (xs , y) x a (l , h) r (inl _) (inr k) p q = ⊥-elim (h (snd (some-at xs a) (k , q)) p r)
    lone-one {suc n} (xs , y) x a (l , h) r (inr i) (inl _) p q = ⊥-elim (h (snd (some-at xs a) (i , p)) q r)
    lone-one {suc n} (xs , y) x a (l , h) r (inr i) (inr k) p q = cong inr (lone-one xs x a l r i k p q)

    one-lone : (xs : Family X n) (x : X) (a : A) → (Shows x a → One xs a) → Lone xs x a
    one-lone {zero}  xs       x a h = tt
    one-lone {suc n} (xs , y) x a h = one-lone xs x a (λ r i k p q → inr-same (h r (inr i) (inr k) p q))
                                    , λ s p r → let i , q = fst (some-at xs a) s in inl≢inr (h r (inl tt) (inr i) p q)

  rare-two : (xs : Family X n) (a : A) → Rare xs a → Two xs a
  rare-two {suc n} (xs , x) a (h , l) = go
    where
    go : Two {suc n} (xs , x) a
    go (inl _) (inl _) _       _ _ _ = inl refl
    go (inl _) (inr j) (inl _) _ _ _ = inr (inr refl)
    go (inl _) (inr j) (inr k) p q r = inr (inl (cong inr (lone-one xs x a l p j k q r)))
    go (inr i) (inl _) (inl _) _ _ _ = inr (inl refl)
    go (inr i) (inl _) (inr k) p q r = inr (inr (cong inr (lone-one xs x a l q i k p r)))
    go (inr i) (inr j) (inl _) p q r = inl (cong inr (lone-one xs x a l r i j p q))
    go (inr i) (inr j) (inr k) p q r = up (rare-two xs a h i j k p q r)
      where
      up : (i ≡ j) ⊎ ((j ≡ k) ⊎ (i ≡ k)) → (inr i ≡ inr j) ⊎ ((inr j ≡ inr k) ⊎ (inr i ≡ inr k))
      up (inl e)       = inl (cong inr e)
      up (inr (inl e)) = inr (inl (cong inr e))
      up (inr (inr e)) = inr (inr (cong inr e))

  two-rare : (xs : Family X n) (a : A) → Two xs a → Rare xs a
  two-rare {zero}  xs       a h = tt
  two-rare {suc n} (xs , x) a h = two-rare xs a earlier , one-lone xs x a λ r i k p q → same i k (h (inr i) (inr k) (inl tt) p q r)
    where
    same : (i k : Var n) → (inr i ≡ inr k) ⊎ ((inr k ≡ inl tt) ⊎ (inr i ≡ inl tt)) → i ≡ k
    same i k (inl e)       = inr-same e
    same i k (inr (inl e)) = ⊥-elim (inl≢inr (sym e))
    same i k (inr (inr e)) = ⊥-elim (inl≢inr (sym e))
    earlier : Two xs a
    earlier i j k p q r = down (h (inr i) (inr j) (inr k) p q r)
      where
      down : (inr i ≡ inr j) ⊎ ((inr j ≡ inr k) ⊎ (inr i ≡ inr k)) → (i ≡ j) ⊎ ((j ≡ k) ⊎ (i ≡ k))
      down (inl e)       = inl (inr-same e)
      down (inr (inl e)) = inr (inl (inr-same e))
      down (inr (inr e)) = inr (inr (inr-same e))

  --------------------------------------------------------------------
  -- 9. The computed limits are the exact number just when the conditions hold.

  private
    take-off : (u e : Nat) → ((u + e) - e) ≡ u
    take-off u zero    = +-zero u
    take-off u (suc e) = trans (cong (_- suc e) (trans (+-comm u (suc e)) (cong suc (+-comm e u)))) (take-off u e)

    put-back : (u e s : Nat) → u + e ≤ s → u ≡ (s - e) → u + e ≡ s
    put-back u zero    s       l q = trans (+-zero u) q
    put-back u (suc e) zero    l q = ⊥-elim (subst (_≤ 0) (trans (+-comm u (suc e)) refl) l)
    put-back u (suc e) (suc s) l q = trans (+-comm u (suc e)) (cong suc (trans (+-comm e u) (put-back u e s (subst (_≤ suc s) (trans (+-comm u (suc e)) (cong suc (+-comm e u))) l) q)))

  upper-exact : (F : Forest n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → (size us ≡ at-most F xs) ⇔ ((a : A) → Connected F xs a)
  upper-exact F xs us U = (λ q a → tied-connected F xs a (upper-tied F xs us U (put-back (size us) (edges F xs) (singles xs) (upper F xs us U) q) a))
    , λ h → trans (sym (take-off (size us) (edges F xs))) (cong (_- edges F xs) (upper-reached F xs us U λ a → connected-tied F xs a (h a)))

  -- For the lower one as a sum: the subtraction stops at zero, and then says less.
  lower-exact : (xs : Family X n) (us : List A) → Listing d (Some xs) us → (singles xs ≡ size us + pairs xs) ⇔ ((a : A) → Two xs a)
  lower-exact xs us U = (λ q a → rare-two xs a (lower-rare xs us U q a)) , λ h → lower-reached xs us U λ a → two-rare xs a (h a)

  at-least-exact : (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Two xs a) → at-least xs ≡ size us
  at-least-exact xs us U h = trans (cong (_- pairs xs) (snd (lower-exact xs us U) h)) (take-off (size us) (pairs xs))

  -- The count of all choices, for comparison
  some-met : (xs : Family X n) (x : X) (a : A) → (Some xs a × Shows x a) ⇔ Some (met-with xs x) a
  some-met {zero}  xs       x a = (λ { (() , _) }) , λ ()
  some-met {suc n} (xs , y) x a = (λ { (inl s , q) → inl (fst (some-met xs x a) (s , q)) ; (inr p , q) → inr (snd (meet-exact y x a) (p , q)) })
                                , λ { (inl s) → let t , q = snd (some-met xs x a) s in inl t , q ; (inr m) → let p , q = fst (meet-exact y x a) m in inr p , q }

  exactly-right : (xs : Family X n) (us : List A) → Listing d (Some xs) us → size us ≡ exactly xs
  exactly-right {zero}  _        us U = no-members us U
  exactly-right {suc n} (xs , x) us U = trans (sym (take-off (size us) K)) (trans (cong (_- K) (one-step xs x us U))
      (trans (cong (λ u → (u + number x) - K) (exactly-right xs (fst (union xs)) (snd (union xs))))
             (cong ((exactly xs + number x) -_) (exactly-right (met-with xs x) (fst (shared xs x)) (listing-as d (fst (shared xs x)) (some-met xs x) (snd (shared xs x)))))))
    where K = size (fst (shared xs x))
