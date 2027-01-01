{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N, the theorems.
--
-- * What is found in the tree is what stands in the list at that number, or nothing in both (`fetch-right`).
-- * So the readers are CA34T's (`same-as-seen`), and CA36N's and CA35T's strict ones (`same-as-once`, `same-as-strict`), for every text and every request, whatever is refused.
-- * With at most 2^k entries no more than k joins are passed for one reference (`few-steps`).
module CA37N.Right where

open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; _≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose)
open import CA14C.Program using (map)
open import CA22B.Text using (Symbol)
open import CA32I.Saved using (Code ; Here ; same-plan)
import CA33I.Together as Several
open Several using (bundle ; header ; Spot ; Unfit)
open import CA34N.Restore using (same-run)
open import CA34T.Once using (Reference ; Shared ; Refusal ; at ; joined ; followed ; resolved ; behind ; known ; seen ; decode ; this-version)
open import CA35T.Canonical using (strictly)
open import CA36N.OnePass using (How ; Form ; in-form ; another ; nowhere ; form-of ; as-it-is ; if-fit ; answered ; of-shared ; strictly-once)
import CA36N.Right as Strict
open import CA37N.Places
open import CA37N.Quick

private variable
  A : Set

------------------------------------------------------------------------
-- 1. THE TREE

-- Its entries from left to right
entries : Places A → List A
entries empty       = []
entries (one x)     = x ∷ []
entries (two _ l r) = entries l ++ entries r

-- Each join knows how many are on its left.
Told : Places A → Set
Told empty       = ⊤
Told (one _)     = ⊤
Told (two k l r) = (k ≡ how-many (entries l)) × (Told l × Told r)

private
  on-the-left : (xs ys : List A) (i : Nat) → (i < how-many xs) ≡ true → at (xs ++ ys) i ≡ at xs i
  on-the-left []       ys i       ()
  on-the-left (x ∷ xs) ys zero    _ = refl
  on-the-left (x ∷ xs) ys (suc i) e = on-the-left xs ys i e

  on-the-right : (xs ys : List A) (i : Nat) → (i < how-many xs) ≡ false → at (xs ++ ys) i ≡ at ys (i - how-many xs)
  on-the-right []       ys i       _ = refl
  on-the-right (x ∷ xs) ys zero    ()
  on-the-right (x ∷ xs) ys (suc i) e = on-the-right xs ys i e

fetch-told : (t : Places A) → Told t → (i : Nat) → fetch t i ≡ at (entries t) i
fetch-told empty       _ i       = refl
fetch-told (one x)     _ zero    = refl
fetch-told (one x)     _ (suc i) = refl
fetch-told (two k l r) (refl , a , b) i = by (i < k) refl
  where
  by : (d : Bool) → (i < k) ≡ d → on-side k l r i d ≡ at (entries l ++ entries r) i
  by true  e = trans (fetch-told l a i) (sym (on-the-left (entries l) (entries r) i e))
  by false e = trans (fetch-told r b (i - k)) (sym (on-the-right (entries l) (entries r) i e))

all-entries : List (Sized A) → List A
all-entries []               = []
all-entries (sized _ t ∷ ts) = entries t ++ all-entries ts

All-told : List (Sized A) → Set
All-told []               = ⊤
All-told (sized a t ∷ ts) = (a ≡ how-many (entries t)) × (Told t × All-told ts)

private
  ++-nil : (xs : List A) → xs ++ [] ≡ xs
  ++-nil []       = refl
  ++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

  ++-over : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-over []       ys zs = refl
  ++-over (x ∷ xs) ys zs = cong (x ∷_) (++-over xs ys zs)

  many-++ : (xs ys : List A) → how-many (xs ++ ys) ≡ how-many xs + how-many ys
  many-++ []       ys = refl
  many-++ (x ∷ xs) ys = cong suc (many-++ xs ys)

alone-told : (xs : List A) → All-told (each-alone xs) × (all-entries (each-alone xs) ≡ xs)
alone-told []       = tt , refl
alone-told (x ∷ xs) = (refl , tt , fst R) , cong (x ∷_) (snd R)
  where
  R = alone-told xs

two-told : (ts : List (Sized A)) → All-told ts → All-told (two-by-two ts) × (all-entries (two-by-two ts) ≡ all-entries ts)
two-told []                             h = h , refl
two-told (sized a s ∷ [])               h = h , refl
two-told (sized a s ∷ sized b t ∷ ts) (e , p , f , q , h) =
  (trans (cong (_+ b) e) (trans (cong (how-many (entries s) +_) f) (sym (many-++ (entries s) (entries t)))) , (e , p , q) , fst R) ,
  trans (++-over (entries s) (entries t) (all-entries (two-by-two ts))) (cong (λ r → entries s ++ (entries t ++ r)) (snd R))
  where
  R = two-told ts h

row-told : (ts : List (Sized A)) → All-told ts → Told (in-a-row ts) × (entries (in-a-row ts) ≡ all-entries ts)
row-told []               h           = tt , refl
row-told (sized a t ∷ ts) (e , p , h) = (e , p , fst R) , cong (entries t ++_) (snd R)
  where
  R = row-told ts h

up-told : (f : Nat) (ts : List (Sized A)) → All-told ts → Told (up f ts) × (entries (up f ts) ≡ all-entries ts)
up-told f       []               h           = tt , refl
up-told zero    (sized _ t ∷ []) (_ , p , _) = p , sym (++-nil (entries t))
up-told (suc f) (sized _ t ∷ []) (_ , p , _) = p , sym (++-nil (entries t))
up-told zero    ts@(sized _ _ ∷ _ ∷ _) h           = row-told ts h
up-told (suc f) ts@(sized _ _ ∷ sized _ _ ∷ _) h = fst R , trans (snd R) (snd (two-told ts h))
  where
  R = up-told f (two-by-two ts) (fst (two-told ts h))

places-told : (xs : List A) → Told (places xs) × (entries (places xs) ≡ xs)
places-told xs = fst R , trans (snd R) (snd (alone-told xs))
  where
  R = up-told (how-many xs) (each-alone xs) (fst (alone-told xs))

fetch-right : (xs : List A) (i : Nat) → fetch (places xs) i ≡ at xs i
fetch-right xs i = trans (fetch-told (places xs) (fst (places-told xs)) i) (cong (λ ys → at ys i) (snd (places-told xs)))

------------------------------------------------------------------------
-- 2. THE READERS

resolved-in-right : (t : Places A) (xs : List A) → ((i : Nat) → fetch t i ≡ at xs i) → (is : List Reference) → resolved-in t is ≡ resolved xs is
resolved-in-right t xs h []             = refl
resolved-in-right t xs h (nothing ∷ is) = cong (joined nothing) (resolved-in-right t xs h is)
resolved-in-right t xs h (just i ∷ is)  = trans (cong (λ x → followed i x (resolved-in t is)) (h i)) (cong (followed i (at xs i)) (resolved-in-right t xs h is))

-- The first reference to no place is the same too, since it is part of the reply.
same-resolved : (xs : List A) (is : List Reference) → resolved-quickly xs is ≡ resolved xs is
same-resolved xs is = resolved-in-right (places xs) xs (fetch-right xs) is

module _ (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  private
    behind-right : (r : Unfit ⊎ List (Maybe (Here c f δ))) (is : List Reference) → behind-quickly c f δ g r is ≡ behind c f δ g r is
    behind-right (inl r)  is = refl
    behind-right (inr hs) is = same-resolved (map g hs) is

    known-right : (s : Maybe Shared) → known-quickly c f δ g s ≡ known c f δ g s
    known-right nothing                                      = refl
    known-right (just (bundle (header v d h ε) zs , is)) = behind-right (Several.compared c f δ (v == this-version) (same-plan c d) (same-run f δ h ε) zs) is

  same-as-seen : (text : List Symbol) → seen-quickly c f δ g text ≡ seen c f δ g text
  same-as-seen text = known-right (decode text)

  module _ (how : How) where

    private
      answered-right : (hs : List (Maybe (Here c f δ))) (is : List Reference) (a : Form) → answered-quickly c f δ g how hs is a ≡ answered how c f δ g hs is a
      answered-right hs is (nowhere i) = refl
      answered-right hs is another     = refl
      answered-right hs is in-form     = cong (as-it-is how c f δ g) (same-resolved (map g hs) is)

      fit-right : (zs : List Spot) (is : List Reference) (r : Unfit ⊎ List (Maybe (Here c f δ))) → if-fit-quickly c f δ g how zs is r ≡ if-fit how c f δ g zs is r
      fit-right zs is (inl r)  = refl
      fit-right zs is (inr hs) = answered-right hs is (form-of how zs is)

      shared-right : (s : Maybe Shared) → of-shared-quickly c f δ g how s ≡ of-shared how c f δ g s
      shared-right nothing                                      = refl
      shared-right (just (bundle (header v d h ε) zs , is)) = fit-right zs is (Several.compared c f δ (v == this-version) (same-plan c d) (same-run f δ h ε) zs)

    same-as-once : (text : List Symbol) → strictly-quickly c f δ g how text ≡ strictly-once how c f δ g text
    same-as-once text = shared-right (decode text)

    -- CA35T's reader, which writes the text again
    same-as-strict : (text : List Symbol) → strictly-quickly c f δ g how text ≡ strictly c f δ g text
    same-as-strict text = trans (same-as-once text) (Strict.same-as-strict how c f δ g text)

------------------------------------------------------------------------
-- 3. HOW MANY STEPS

-- The joins that are passed on the way to number i
mutual

  steps : Places A → Nat → Nat
  steps empty       i = 0
  steps (one _)     i = 0
  steps (two k l r) i = suc (steps-on k l r i (i < k))

  steps-on : Nat → Places A → Places A → Nat → Bool → Nat
  steps-on k l r i true  = steps l i
  steps-on k l r i false = steps r (i - k)

-- No more than d joins above one another
Flat : Nat → Places A → Set
Flat d       empty       = ⊤
Flat d       (one _)     = ⊤
Flat zero    (two _ _ _) = ⊥
Flat (suc d) (two _ l r) = Flat d l × Flat d r

All-flat : Nat → List (Sized A) → Set
All-flat d []               = ⊤
All-flat d (sized _ t ∷ ts) = Flat d t × All-flat d ts

steps-flat : (d : Nat) (t : Places A) → Flat d t → (i : Nat) → steps t i ≤ d
steps-flat d       empty       _       i = tt
steps-flat d       (one _)     _       i = tt
steps-flat (suc d) (two k l r) (a , b) i = by (i < k)
  where
  by : (e : Bool) → steps-on k l r i e ≤ d
  by true  = steps-flat d l a i
  by false = steps-flat d r b (i - k)

private
  deeper : (d : Nat) (t : Places A) → Flat d t → Flat (suc d) t
  deeper d       empty       _       = tt
  deeper d       (one _)     _       = tt
  deeper (suc d) (two _ l r) (a , b) = deeper d l a , deeper d r b

  two-flat : (d : Nat) (ts : List (Sized A)) → All-flat d ts → All-flat (suc d) (two-by-two ts)
  two-flat d []                             _           = tt
  two-flat d (sized _ t ∷ [])               (a , _)     = deeper d t a , tt
  two-flat d (sized _ s ∷ sized _ t ∷ ts) (a , b , h) = (a , b) , two-flat d ts h

  alone-flat : (xs : List A) → All-flat 0 (each-alone xs)
  alone-flat []       = tt
  alone-flat (_ ∷ xs) = tt , alone-flat xs

-- 2^k
power : Nat → Nat
power zero    = 1
power (suc k) = power k + power k

private
  twice : (a b : Nat) → suc (suc a) ≤ suc b + suc b → a ≤ b + b
  twice a b h = subst (suc a ≤_) (+-suc b b) h
    where
    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)

  halved : (ts : List (Sized A)) (m : Nat) → how-many ts ≤ m + m → how-many (two-by-two ts) ≤ m
  halved []                             m       h = tt
  halved (_ ∷ [])                       zero    ()
  halved (sized _ _ ∷ [])               (suc m) h = tt
  halved (_ ∷ _ ∷ ts)                   zero    ()
  halved (sized _ _ ∷ sized _ _ ∷ ts) (suc m) h = halved ts m (twice (how-many ts) m h)

  up-flat : (k f d : Nat) (ts : List (Sized A)) → how-many ts ≤ power k → k ≤ f → All-flat d ts → Flat (k + d) (up f ts)
  up-flat k       f       d []                             h q a       = tt
  up-flat k       zero    d (sized _ t ∷ [])               h q (a , _) = more k t a
    where
    more : (k : Nat) (t : Places _) → Flat d t → Flat (k + d) t
    more zero    t a = a
    more (suc k) t a = deeper (k + d) t (more k t a)
  up-flat k       (suc f) d (sized _ t ∷ [])               h q (a , _) = more k t a
    where
    more : (k : Nat) (t : Places _) → Flat d t → Flat (k + d) t
    more zero    t a = a
    more (suc k) t a = deeper (k + d) t (more k t a)
  up-flat zero    f       d (_ ∷ _ ∷ _)                    ()
  up-flat (suc k) zero    d (_ ∷ _ ∷ _)                    h ()
  up-flat (suc k) (suc f) d ts@(sized _ _ ∷ sized _ _ ∷ _) h q a       =
    subst (λ e → Flat e (up f (two-by-two ts))) (+-suc k d) (up-flat k f (suc d) (two-by-two ts) (halved ts (power k) h) q (two-flat d ts a))
    where
    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)

  alone-many : (xs : List A) → how-many (each-alone xs) ≡ how-many xs
  alone-many []       = refl
  alone-many (_ ∷ xs) = cong suc (alone-many xs)

  +-nil : (a : Nat) → a + 0 ≡ a
  +-nil zero    = refl
  +-nil (suc a) = cong suc (+-nil a)

-- `k ≤ how-many xs` only leaves out exponents that are needlessly large.
few-steps : (k : Nat) (xs : List A) → how-many xs ≤ power k → k ≤ how-many xs → (i : Nat) → steps (places xs) i ≤ k
few-steps k xs h q i = steps-flat k (places xs) (subst (λ e → Flat e (places xs)) (+-nil k)
  (up-flat k (how-many xs) 0 (each-alone xs) (subst (_≤ power k) (sym (alone-many xs)) h) q (alone-flat xs))) i
