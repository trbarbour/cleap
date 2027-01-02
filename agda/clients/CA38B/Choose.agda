{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: two guards for a condition, or proof that no two do it. If guards at two pairs work with names for some condition M, then M says "H, or
-- one of the two pairs". So one try for each two pairs decides it. This is the specification. What runs is CA38B.Fast.
module CA38B.Choose where

open import Agda.Builtin.Nat using (_==_; _<_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA35B.Depths using (not)
open import CA35B.Language
open import CA36A.Wider using (pair-at; or-pair; Guarded-by)
open import CA37B.Choose using (Beyond; Alike)

------------------------------------------------------------------------
-- 1. Two guards

-- Does the second pair come after the first one, in the order of x and then y?
later : (u v u′ v′ : Nat) → Bool
later u v u′ v′ = (u < u′) || ((u == u′) && (v < v′))

-- H, or one of the two pairs
or-both : (u v u′ v′ : Nat) → Condition → Condition
or-both u v u′ v′ H = or-pair u′ v′ (or-pair u v H)

-- Guards at the two pairs with names for some M, for all pairs that the search meets
Guarded-by-two : Condition → (b u v u′ v′ : Nat) → Set
Guarded-by-two H b u v u′ v′ = Σ Condition λ M → (Σ (Nat → Maybe Bool) λ f → Σ (Nat → Maybe Bool) λ d → Fits M b f d)
  × ((x y : Nat) → x ≤ b → y ≤ x → ((M x y && not (pair-at u v x y)) && not (pair-at u′ v′ x y)) ≡ H x y)

record Double (H : Condition) (b : Nat) : Set where
  constructor double-guard
  field
    u v u′ v′ : Nat
    unwanted  : H u v ≡ false
    unwanted′ : or-pair u v H u′ v′ ≡ false
    others    : Named (or-both u v u′ v′ H) b
open Double public

-- Neither names nor any one or two guards with names say it.
Beyond-two : Condition → Nat → Set
Beyond-two H b = Beyond H b × ((u v u′ v′ : Nat) → Guarded-by-two H b u v u′ v′ → ⊥)

------------------------------------------------------------------------
-- 2. Pairs

private
  absurd : {A : Set} → true ≡ false → A
  absurd ()

  equal : (m n : Nat) → (m == n) ≡ true → m ≡ n
  equal zero    zero    e = refl
  equal zero    (suc n) ()
  equal (suc m) zero    ()
  equal (suc m) (suc n) e = cong suc (equal m n e)

  both-true : (a c : Bool) → (a && c) ≡ true → (a ≡ true) × (c ≡ true)
  both-true true  c e = refl , e
  both-true false c ()

  is-pair : (u v x y : Nat) → pair-at u v x y ≡ true → (x ≡ u) × (y ≡ v)
  is-pair u v x y e = equal x u (fst (both-true (x == u) _ e)) , equal y v (snd (both-true (x == u) _ e))

  irreflexive : (n : Nat) → (n < n) ≡ false
  irreflexive zero    = refl
  irreflexive (suc n) = irreflexive n

  sure : (n : Nat) → (n == n) ≡ true
  sure zero    = refl
  sure (suc n) = sure n

  false-or-true : (a : Bool) → (a ≡ true → ⊥) → a ≡ false
  false-or-true true  h = ⊥-elim (h refl)
  false-or-true false h = refl

-- A later pair isn't the same one.
later-differs : (u v u′ v′ : Nat) → later u v u′ v′ ≡ true → pair-at u v u′ v′ ≡ false
later-differs u v u′ v′ l = false-or-true _ λ e → let i , j = is-pair u v u′ v′ e in absurd (trans (sym l) (trans (cong (λ u′ → later u v u′ v′) i) (trans (cong (later u v u) j) never)))
  where
  never : later u v u v ≡ false
  never = trans (cong (_|| ((u == u) && (v < v))) (irreflexive u)) (trans (cong (_&& (v < v)) (sure u)) (irreflexive v))

data Order (u v u′ v′ : Nat) : Set where
  same   : u ≡ u′ → v ≡ v′ → Order u v u′ v′
  after  : later u v u′ v′ ≡ true → Order u v u′ v′
  before : later u′ v′ u v ≡ true → Order u v u′ v′

order : (u v u′ v′ : Nat) → Order u v u′ v′
order u v u′ v′ = by (three u u′) (three v v′)
  where
  Three : Nat → Nat → Set
  Three m n = ((m < n) ≡ true) ⊎ (m ≡ n) ⊎ ((n < m) ≡ true)
  three : (m n : Nat) → Three m n
  three zero    zero    = inr (inl refl)
  three zero    (suc n) = inl refl
  three (suc m) zero    = inr (inr refl)
  three (suc m) (suc n) = up (three m n)
    where
    up : Three m n → Three (suc m) (suc n)
    up (inl h)       = inl h
    up (inr (inl h)) = inr (inl (cong suc h))
    up (inr (inr h)) = inr (inr h)
  second : (m n k l : Nat) → m ≡ n → (k < l) ≡ true → ((m < n) || ((m == n) && (k < l))) ≡ true
  second m n k l refl h = trans (cong (_|| ((m == m) && (k < l))) (irreflexive m)) (trans (cong (_&& (k < l)) (sure m)) h)
  by : Three u u′ → Three v v′ → Order u v u′ v′
  by (inl h)       _             = after (cong (_|| ((u == u′) && (v < v′))) h)
  by (inr (inr h)) _             = before (cong (_|| ((u′ == u) && (v′ < v))) h)
  by (inr (inl i)) (inl h)       = after (second u u′ v v′ i h)
  by (inr (inl i)) (inr (inl j)) = same i j
  by (inr (inl i)) (inr (inr h)) = before (second u′ u v′ v (sym i) h)

------------------------------------------------------------------------
-- 3. The decision

-- Either something is found below m, or P holds for all numbers up to m.
up-to : {A : Set} {P : Nat → Set} (m : Nat) → ((i : Nat) → i ≤ m → A ⊎ P i) → A ⊎ ((i : Nat) → i ≤ m → P i)
up-to zero    h = by (h 0 tt)
  where
  by : _ ⊎ _ → _ ⊎ ((i : Nat) → i ≤ 0 → _)
  by (inl a) = inl a
  by (inr p) = inr λ { zero _ → p ; (suc i) k → ⊥-elim k }
up-to {A} {P} (suc m) h = by (h 0 tt) (up-to m λ i i≤ → h (suc i) i≤)
  where
  by : A ⊎ P 0 → A ⊎ ((i : Nat) → i ≤ m → P (suc i)) → A ⊎ ((i : Nat) → i ≤ suc m → P i)
  by (inl a) _       = inl a
  by (inr p) (inl a) = inl a
  by (inr p) (inr q) = inr λ { zero _ → p ; (suc i) i≤ → q i i≤ }

-- Two pairs don't do it.
Fails : Condition → (b u v u′ v′ : Nat) → Set
Fails H b u v u′ v′ = H u v ≡ false → later u v u′ v′ ≡ true → H u′ v′ ≡ false → No-names (or-both u v u′ v′ H) b

module _ (H : Condition) (b u v u′ v′ : Nat) where

  of-names : H u v ≡ false → later u v u′ v′ ≡ true → H u′ v′ ≡ false → Named (or-both u v u′ v′ H) b ⊎ No-names (or-both u v u′ v′ H) b → Double H b ⊎ Fails H b u v u′ v′
  of-names e l e′ (inl n) = inl (double-guard u v u′ v′ e (trans (cong (_|| pair-at u v u′ v′) e′) (later-differs u v u′ v′ l)) n)
  of-names e l e′ (inr k) = inr λ _ _ _ → k

  -- `h` says whether the first pair is wanted, `l` whether the second one is later, and `h′` whether that one is wanted.
  of-values : (h : Bool) → H u v ≡ h → (l : Bool) → later u v u′ v′ ≡ l → (h′ : Bool) → H u′ v′ ≡ h′ → Double H b ⊎ Fails H b u v u′ v′
  of-values true  e l     q h′    e′ = inr λ d _ _ → absurd (trans (sym e) d)
  of-values false e false q h′    e′ = inr λ _ d _ → absurd (trans (sym d) q)
  of-values false e true  q true  e′ = inr λ _ _ d → absurd (trans (sym e′) d)
  of-values false e true  q false e′ = of-names e q e′ (names? (or-both u v u′ v′ H) b)

  try-two : Double H b ⊎ Fails H b u v u′ v′
  try-two = of-values (H u v) refl (later u v u′ v′) refl (H u′ v′) refl

None : Condition → Nat → Set
None H b = (u : Nat) → u ≤ b → (v : Nat) → v ≤ u → (u′ : Nat) → u′ ≤ b → (v′ : Nat) → v′ ≤ u′ → Fails H b u v u′ v′

find-two : (H : Condition) (b : Nat) → Double H b ⊎ None H b
find-two H b = up-to b λ u _ → up-to u λ v _ → up-to b λ u′ _ → up-to u′ λ v′ _ → try-two H b u v u′ v′

------------------------------------------------------------------------
-- 4. If nothing is found, no two pairs and no M work.

private
  inside : (m n : Nat) → (m ≤ n) ⊎ (m ≤ n → ⊥)
  inside zero    n       = inl tt
  inside (suc m) zero    = inr λ h → h
  inside (suc m) (suc n) = inside m n

  -- A guard that takes no pair of M away, or one that does
  Idle Busy : Condition → (b u v : Nat) → Set
  Idle M b u v = (x y : Nat) → x ≤ b → y ≤ x → pair-at u v x y ≡ true → M x y ≡ false
  Busy M b u v = (u ≤ b) × (v ≤ u) × (M u v ≡ true)

  idle-or-busy : (M : Condition) (b u v : Nat) → Idle M b u v ⊎ Busy M b u v
  idle-or-busy M b u v = by (inside u b) (inside v u) (M u v) refl
    where
    out : ((u ≤ b) → (v ≤ u) → ⊥) → Idle M b u v
    out h x y x≤ y≤ q = let i , j = is-pair u v x y q in ⊥-elim (h (subst (_≤ b) i x≤) (subst (λ y → y ≤ u) j (subst (y ≤_) i y≤)))
    by : (u ≤ b) ⊎ (u ≤ b → ⊥) → (v ≤ u) ⊎ (v ≤ u → ⊥) → (m : Bool) → M u v ≡ m → Idle M b u v ⊎ Busy M b u v
    by (inr n)  _        m     e = inl (out λ h _ → n h)
    by (inl _)  (inr n)  m     e = inl (out λ _ h → n h)
    by (inl u≤) (inl v≤) true  e = inr (u≤ , v≤ , e)
    by (inl _)  (inl _)  false e = inl λ x y _ _ q → let i , j = is-pair u v x y q in trans (cong (λ x → M x y) i) (trans (cong (M u) j) e)

  first-idle : (m p q : Bool) → (p ≡ true → m ≡ false) → (m && not q) ≡ ((m && not p) && not q)
  first-idle true  true  q h = absurd (h refl)
  first-idle true  false q h = refl
  first-idle false p     q h = refl

  second-idle : (m p q : Bool) → (q ≡ true → (m && not p) ≡ false) → (m && not p) ≡ ((m && not p) && not q)
  second-idle m p true  h = trans (h refl) (sym (no (m && not p)))
    where
    no : (a : Bool) → (a && false) ≡ false
    no true  = refl
    no false = refl
  second-idle m p false h = sym (yes (m && not p))
    where
    yes : (a : Bool) → (a && true) ≡ a
    yes true  = refl
    yes false = refl

  swapped : (m p q : Bool) → ((m && not q) && not p) ≡ ((m && not p) && not q)
  swapped true  true  true  = refl
  swapped true  true  false = refl
  swapped true  false true  = refl
  swapped true  false false = refl
  swapped false p     q     = refl

  rebuilt : (m p q : Bool) → (p ≡ true → m ≡ true) → (q ≡ true → m ≡ true) → m ≡ ((((m && not p) && not q) || p) || q)
  rebuilt true  true  true  h k = refl
  rebuilt true  true  false h k = refl
  rebuilt true  false true  h k = refl
  rebuilt true  false false h k = refl
  rebuilt false true  q     h k = h refl
  rebuilt false false true  h k = k refl
  rebuilt false false false h k = refl

  taken : (m p q : Bool) → p ≡ true → ((m && not p) && not q) ≡ false
  taken true  true  q e = refl
  taken true  false q e = absurd (sym e)
  taken false p     q e = refl

no-two : (H : Condition) (b : Nat) → Beyond H b → None H b → (u v u′ v′ : Nat) → Guarded-by-two H b u v u′ v′ → ⊥
no-two H b (_ , one) none u v u′ v′ (M , (f , d , fit) , e) = by (idle-or-busy M b u v) (idle-or-busy (λ x y → M x y && not (pair-at u v x y)) b u′ v′)
  where
  fits = f , d , fit
  here : (u v : Nat) → pair-at u v u v ≡ true
  here u v = trans (cong (_&& (v == v)) (sure u)) (sure v)
  -- M holds where a busy guard stands.
  there : {u v : Nat} → M u v ≡ true → (x y : Nat) → pair-at u v x y ≡ true → M x y ≡ true
  there {u} {v} h x y q = let i , j = is-pair u v x y q in trans (cong (λ x → M x y) i) (trans (cong (M u) j) h)
  -- Two different busy guards, in order
  failed : (u v u′ v′ : Nat) → ((x y : Nat) → x ≤ b → y ≤ x → ((M x y && not (pair-at u v x y)) && not (pair-at u′ v′ x y)) ≡ H x y)
         → Busy M b u v → Busy M b u′ v′ → later u v u′ v′ ≡ true → ⊥
  failed u v u′ v′ e (u≤ , v≤ , h) (u′≤ , v′≤ , h′) l = none u u≤ v v≤ u′ u′≤ v′ v′≤
    (trans (sym (e u v u≤ v≤)) (taken (M u v) (pair-at u v u v) (pair-at u′ v′ u v) (here u v))) l
    (trans (sym (e u′ v′ u′≤ v′≤)) (trans (sym (swapped (M u′ v′) (pair-at u v u′ v′) (pair-at u′ v′ u′ v′))) (taken (M u′ v′) (pair-at u′ v′ u′ v′) (pair-at u v u′ v′) (here u′ v′))))
    f d λ x y x≤ y≤ → trans (fit x y x≤ y≤) (trans (rebuilt (M x y) (pair-at u v x y) (pair-at u′ v′ x y) (there h x y) (there h′ x y))
      (cong (λ a → (a || pair-at u v x y) || pair-at u′ v′ x y) (e x y x≤ y≤)))
  by : Idle M b u v ⊎ Busy M b u v → Idle (λ x y → M x y && not (pair-at u v x y)) b u′ v′ ⊎ Busy (λ x y → M x y && not (pair-at u v x y)) b u′ v′ → ⊥
  by (inl i) _       = one u′ v′ (M , fits , λ x y x≤ y≤ → trans (first-idle (M x y) (pair-at u v x y) (pair-at u′ v′ x y) (i x y x≤ y≤)) (e x y x≤ y≤))
  by (inr _) (inl i) = one u v (M , fits , λ x y x≤ y≤ → trans (second-idle (M x y) (pair-at u v x y) (pair-at u′ v′ x y) (i x y x≤ y≤)) (e x y x≤ y≤))
  by (inr k) (inr (u′≤ , v′≤ , h′)) = on (order u v u′ v′)
    where
    k′ : Busy M b u′ v′
    k′ = u′≤ , v′≤ , fst (both-true (M u′ v′) _ h′)
    on : Order u v u′ v′ → ⊥
    on (same i j) = absurd (trans (sym (snd (both-true (M u′ v′) _ h′))) (cong not (trans (cong (λ n → pair-at n v u′ v′) i) (trans (cong (λ n → pair-at u′ n u′ v′) j) (here u′ v′)))))
    on (after l)  = failed u v u′ v′ e k k′ l
    on (before l) = failed u′ v′ u v (λ x y x≤ y≤ → trans (swapped (M x y) (pair-at u v x y) (pair-at u′ v′ x y)) (e x y x≤ y≤)) k′ k l

decide-two : (H : Condition) (b : Nat) → Beyond H b → Double H b ⊎ Beyond-two H b
decide-two H b n = by (find-two H b)
  where
  by : Double H b ⊎ None H b → Double H b ⊎ Beyond-two H b
  by (inl g) = inl g
  by (inr k) = inr (n , no-two H b n k)

-- The refusal is about the meaning for the pairs that the search meets.
beyond-two-alike : (b : Nat) (H H′ : Condition) → Alike b H H′ → Beyond-two H b → Beyond-two H′ b
beyond-two-alike b H H′ e (n , none) = CA37B.Choose.beyond-alike b H H′ e n ,
  λ { u v u′ v′ (M , w , h) → none u v u′ v′ (M , w , λ x y x≤ y≤ → trans (h x y x≤ y≤) (sym (e x y x≤ y≤))) }
  where
  import CA37B.Choose
