{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31G, the theorems, for any members that each show finitely many things, where each thing has a
-- mass, a natural number, the same in every member that shows it. A thing of mass m counts as m
-- things: the thing with the numbers below m. CA29D and CA30D are about any things, so all that they say
-- about numbers of things holds for masses. No new inequality is proved here.
module CA31G.Exact where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; _≟_ ; each ; ∈-each ; _≅_ ; to ; from ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (never)
open import CA10E.Budgets using (≤-trans)
open import CA13H.Language using (Var ; _⇔_)
open import CA14C.Contract using (≤-or-more)
open import CA15C.Finite using (Once ; size)
open import CA18H.Lists using (total ; size-each ; total-same ; each-once)
open import CA28P.Lists using (Listing ; as-long)
open import CA29D.Exact using (listing-as) renaming (module General to Pairs)
open import CA29D.Forest
open import CA30D.Exact using () renaming (module General to Triples)
open import CA30D.Triples using (Plan ; prefixes ; module Corrected)

private variable
  A B : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Copies of a thing: with each number below its mass

pair-discrete : Discrete A → Discrete B → Discrete (A × B)
pair-discrete d e (a , b) (a′ , b′) = by (d a a′) (e b b′)
  where
  by : Dec (a ≡ a′) → Dec (b ≡ b′) → Dec ((a , b) ≡ (a′ , b′))
  by (yes refl) (yes refl) = yes refl
  by (no k)     _          = no λ e → k (cong fst e)
  by (yes _)    (no k)     = no λ e → k (cong snd e)

copy : A → Nat → List (A × Nat)
copy a zero    = []
copy a (suc m) = (a , m) ∷ copy a m

size-copy : (a : A) (m : Nat) → size (copy a m) ≡ m
size-copy a zero    = refl
size-copy a (suc m) = cong suc (size-copy a m)

private
  up : (k m : Nat) → suc k ≤ m → suc k ≤ suc m
  up zero    m l = tt
  up (suc k) (suc m) l = up k m l

  last-one : (m : Nat) → suc m ≤ suc m
  last-one zero    = tt
  last-one (suc m) = last-one m

  below-or-top : (k m : Nat) → suc k ≤ suc m → (m ≡ k) ⊎ (suc k ≤ m)
  below-or-top zero    zero    l = inl refl
  below-or-top zero    (suc m) l = inr tt
  below-or-top (suc k) (suc m) l = by (below-or-top k m l)
    where
    by : (m ≡ k) ⊎ (suc k ≤ m) → (suc m ≡ suc k) ⊎ (suc (suc k) ≤ suc m)
    by (inl e) = inl (cong suc e)
    by (inr h) = inr h

copy-exact : (a : A) (m : Nat) (b : A) (k : Nat) → (b , k) ∈ copy a m ⇔ ((a ≡ b) × (suc k ≤ m))
copy-exact a zero    b k = (λ ()) , λ { (_ , ()) }
copy-exact a (suc m) b k = (λ { (inl e) → cong fst e , subst (λ j → suc j ≤ suc m) (cong snd e) (last-one m) ; (inr i) → let e , l = fst (copy-exact a m b k) i in e , up k m l })
  , λ (e , l) → by e (below-or-top k m l)
  where
  by : a ≡ b → (m ≡ k) ⊎ (suc k ≤ m) → (b , k) ∈ copy a (suc m)
  by refl (inl refl) = inl refl
  by e    (inr l)    = inr (snd (copy-exact a m b k) (e , l))

-- The copies of the things with P
Copied : (A → Nat) → (A → Set) → A × Nat → Set
Copied w P (a , k) = P a × (suc k ≤ w a)

module _ (d : Discrete A) (w : A → Nat) where

  copies : List A → List (A × Nat)
  copies xs = each xs λ a → copy a (w a)

  size-copies : (xs : List A) → size (copies xs) ≡ total w xs
  size-copies xs = trans (size-each xs (λ a → copy a (w a))) (total-same _ w xs λ a _ → size-copy a (w a))

  copies-list : {P : A → Set} (xs : List A) → Listing d P xs → Listing (pair-discrete d _≟_) (Copied w P) (copies xs)
  copies-list {P} xs (o , h) = each-once xs (λ a → copy a (w a)) fst (λ a (b , k) m → sym (fst (fst (copy-exact a (w a) b k) m))) o (λ a → once a (w a))
    , λ (b , k) → (λ m → into b k (to (∈-each xs _) m)) , λ (p , l) → from (∈-each xs _) (b , snd (h b) p , snd (copy-exact b (w b) b k) (refl , l))
    where
    into : (b : A) (k : Nat) → Σ A (λ a → (a ∈ xs) × ((b , k) ∈ copy a (w a))) → Copied w P (b , k)
    into b k (a , m , c) = subst (λ b → Copied w P (b , k)) (fst E) (fst (h a) m , snd E)
      where E = fst (copy-exact a (w a) b k) c
    not-below : (a : A) (m : Nat) (c : A × Nat) → (a , m) ≡ c → c ∈ copy a m → ⊥
    not-below a m c refl j = never m (snd (fst (copy-exact a m a m) j))
    once : (a : A) (m : Nat) → Once (copy a m)
    once a (suc m) c (inl e) (inl f) = cong inl (Kics.Bag.unique (pair-discrete d _≟_) e f)
    once a (suc m) c (inr i) (inr j) = cong inr (once a m c i j)
    once a (suc m) c (inl e) (inr j) = ⊥-elim (not-below a m c e j)
    once a (suc m) c (inr i) (inl f) = ⊥-elim (not-below a m c f i)

------------------------------------------------------------------------
-- 2. The same sums, if the numbers of all members and of what they have in common are the same

private
  sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sums refl refl = refl

Every : {X : Set} → (X → Set) → Family X n → Set
Every {n = zero}  P _        = ⊤
Every {n = suc n} P (xs , x) = Every P xs × P x

every-at : {X : Set} {P : X → Set} (xs : Family X n) → Every P xs → (i : Var n) → P (at xs i)
every-at {n = suc n} (xs , x) (h , p) (inl _) = p
every-at {n = suc n} (xs , x) (h , p) (inr i) = every-at xs h i

module Same {X : Set} (meet : X → X → X) (number number′ : X → Nat) (P : X → Set)
            (kept : (x y : X) → P x → P (meet x y)) (same : (x : X) → P x → number x ≡ number′ x) where
  private
    module S  = Sums meet number
    module S′ = Sums meet number′
    module C  = Corrected meet number
    module C′ = Corrected meet number′

  singles-same : (xs : Family X n) → Every P xs → S.singles xs ≡ S′.singles xs
  singles-same {zero}  _        _       = refl
  singles-same {suc n} (xs , x) (h , p) = sums (singles-same xs h) (same x p)

  edges-same : (F : Forest n) (xs : Family X n) → Every P xs → S.edges F xs ≡ S′.edges F xs
  edges-same {zero}  _       _        _       = refl
  edges-same {suc n} (F , o) (xs , x) (h , p) = sums (edges-same F xs h) (parent o)
    where
    parent : (o : Maybe (Var n)) → S.with-parent o xs x ≡ S′.with-parent o xs x
    parent nothing  = refl
    parent (just i) = same _ (kept (at xs i) x (every-at xs h i))

  each-same : (xs : Family X n) (x : X) → Every P xs → S.with-each xs x ≡ S′.with-each xs x
  each-same {zero}  _        x _       = refl
  each-same {suc n} (xs , y) x (h , p) = sums (each-same xs x h) (same _ (kept y x p))

  pairs-same : (xs : Family X n) → Every P xs → S.pairs xs ≡ S′.pairs xs
  pairs-same {zero}  _        _       = refl
  pairs-same {suc n} (xs , x) (h , p) = sums (pairs-same xs h) (each-same xs x h)

  over-same : (F : Forest n) (xs : Family X n) (x : X) → Every P xs → C.over F xs x ≡ C′.over F xs x
  over-same {zero}  _       _        x _       = refl
  over-same {suc n} (F , o) (xs , y) x (h , p) = sums (over-same F xs x h) (edge o)
    where
    edge : (o : Maybe (Var n)) → C.with-edge o xs y x ≡ C′.with-edge o xs y x
    edge nothing  = refl
    edge (just i) = same _ (kept _ x (kept (at xs i) y (every-at xs h i)))

  triples-same : (Q : Plan n) (xs : Family X n) → Every P xs → C.triples Q xs ≡ C′.triples Q xs
  triples-same {zero}  _       _        _       = refl
  triples-same {suc n} (Q , F) (xs , x) (h , p) = sums (triples-same Q xs h) (over-same F xs x h)

------------------------------------------------------------------------
-- 3. The members, as in CA29D, and one weight for each thing

module Weighed {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a)) (w : A → Nat) where

  -- What all the things of a member weigh
  mass : X → Nat
  mass x = total w (fst (listed x))

  private
    d′ = pair-discrete d _≟_

    Shows′ : X → A × Nat → Set
    Shows′ x = Copied w (Shows x)

    listed′ : (x : X) → Σ (List (A × Nat)) (Listing d′ (Shows′ x))
    listed′ x = copies d w (fst (listed x)) , copies-list d w (fst (listed x)) (snd (listed x))

    meet-exact′ : (x y : X) (c : A × Nat) → Shows′ (meet x y) c ⇔ (Shows′ x c × Shows′ y c)
    meet-exact′ x y (a , k) = (λ (p , l) → let s , t = fst (meet-exact x y a) p in (s , l) , (t , l)) , λ ((s , l) , (t , _)) → snd (meet-exact x y a) (s , t) , l

    mass-right : (x : X) (cs : List (A × Nat)) → Listing d′ (Shows′ x) cs → size cs ≡ mass x
    mass-right x cs L = trans (as-long d′ cs (fst (listed′ x)) L (snd (listed′ x)) λ _ → (λ p → p) , λ p → p) (size-copies d w (fst (listed x)))

    module P  = Pairs d Shows listed meet meet-exact (λ x → size (fst (listed x))) (λ x xs L → as-long d xs (fst (listed x)) L (snd (listed x)) λ _ → (λ p → p) , λ p → p)
    module T  = Triples d Shows listed meet meet-exact (λ x → size (fst (listed x))) (λ x xs L → as-long d xs (fst (listed x)) L (snd (listed x)) λ _ → (λ p → p) , λ p → p)
    module P′ = Pairs d′ Shows′ listed′ meet meet-exact′ mass mass-right
    module T′ = Triples d′ Shows′ listed′ meet meet-exact′ mass mass-right

  open P public using (Some ; Connected ; Two)
  open T public using (Linked)
  open Sums meet mass
  open Corrected meet mass

  private
    some-copied : (xs : Family X n) (a : A) (k : Nat) → Copied w (Some xs) (a , k) ⇔ P′.Some xs (a , k)
    some-copied {zero}  _        a k = (λ ()) , λ ()
    some-copied {suc n} (xs , x) a k = (λ { (inl p , l) → inl (fst (some-copied xs a k) (p , l)) ; (inr p , l) → inr (p , l) })
      , λ { (inl p) → let q , l = snd (some-copied xs a k) p in inl q , l ; (inr (p , l)) → inr p , l }

    all-copies : (xs : Family X n) (us : List A) → Listing d (Some xs) us → Listing d′ (P′.Some xs) (copies d w us)
    all-copies xs us U = listing-as d′ (copies d w us) (λ (a , k) → some-copied xs a k) (copies-list d w us U)

    -- Every sum below is about `copies us`, and its length is the mass of `us`.
    mass-of : (us : List A) → size (copies d w us) ≡ total w us
    mass-of = size-copies d w

    one : (k m : Nat) → suc k ≤ m → 1 ≤ m
    one k (suc m) l = tt

  -- A thing that weighs nothing has no copy. Otherwise its first copy tells how its members hang together.
  Weighs : A → Set
  Weighs a = 1 ≤ w a

  private
    connected-copy : (F : Forest n) (xs : Family X n) (a : A) (k : Nat) → (suc k ≤ w a → Connected F xs a) → P′.Connected F xs (a , k)
    connected-copy F xs a k c colour e i j (p , l) (q , _) = c l colour (λ i′ j′ h p′ q′ → e i′ j′ h (p′ , l) (q′ , l)) i j p q

    copy-connected : (F : Forest n) (xs : Family X n) (a : A) → Weighs a → P′.Connected F xs (a , 0) → Connected F xs a
    copy-connected F xs a l c colour e i j p q = c colour (λ i′ j′ h p′ q′ → e i′ j′ h (fst p′) (fst q′)) i j (p , l) (q , l)

    linked-copy : (Q : Plan n) (xs : Family X n) (a : A) (k : Nat) → (suc k ≤ w a → Linked Q xs a) → T′.Linked Q xs (a , k)
    linked-copy {zero}  _       _        a k h = tt
    linked-copy {suc n} (Q , F) (xs , x) a k h = linked-copy Q xs a k (λ l → fst (h l)) , λ (p , _) → connected-copy F xs a k λ l → snd (h l) p

    copy-linked : (Q : Plan n) (xs : Family X n) (a : A) → Weighs a → T′.Linked Q xs (a , 0) → Linked Q xs a
    copy-linked {zero}  _       _        a l h       = tt
    copy-linked {suc n} (Q , F) (xs , x) a l (h , g) = copy-linked Q xs a l h , λ p → copy-connected F xs a l (g (p , l))

    two-copy : (xs : Family X n) (a : A) (k : Nat) → (suc k ≤ w a → Two xs a) → P′.Two xs (a , k)
    two-copy xs a k h i j m p q r = h (snd p) i j m (fst p) (fst q) (fst r)

    copy-two : (xs : Family X n) (a : A) → Weighs a → P′.Two xs (a , 0) → Two xs a
    copy-two xs a l h i j m p q r = h i j m (p , l) (q , l) (r , l)

  module _ (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where

    -- union + edges ≤ members ≤ union + pairs, and members + triples ≤ union + pairs, as masses
    mass-upper : (F : Forest n) → total w us + edges F xs ≤ singles xs
    mass-upper F = subst (λ m → m + edges F xs ≤ singles xs) (mass-of us) (P′.upper F xs (copies d w us) (all-copies xs us U))

    mass-lower : singles xs ≤ total w us + pairs xs
    mass-lower = subst (λ m → singles xs ≤ m + pairs xs) (mass-of us) (P′.lower xs (copies d w us) (all-copies xs us U))

    mass-corrected : (Q : Plan n) → singles xs + triples Q xs ≤ total w us + pairs xs
    mass-corrected Q = subst (λ m → singles xs + triples Q xs ≤ m + pairs xs) (mass-of us) (T′.lower-corrected Q xs (copies d w us) (all-copies xs us U))

    -- The computed limits
    mass-between : (F : Forest n) (Q : Plan n) → (at-least xs ≤ corrected Q xs) × ((corrected Q xs ≤ total w us) × (total w us ≤ at-most F xs))
    mass-between F Q = fst C , (subst (corrected Q xs ≤_) (mass-of us) (snd C) , subst (_≤ at-most F xs) (mass-of us) (snd (P′.between F xs (copies d w us) (all-copies xs us U))))
      where C = T′.corrected-between Q xs (copies d w us) (all-copies xs us U)

    -- When they are equalities. Only the things that weigh something count.
    upper-when : (F : Forest n) → (total w us ≡ at-most F xs) ⇔ ((a : A) → Weighs a → Connected F xs a)
    upper-when F = (λ e a l → copy-connected F xs a l (fst E (trans (mass-of us) e) (a , 0)))
                 , λ h → trans (sym (mass-of us)) (snd E λ (a , k) → connected-copy F xs a k λ l → h a (one k (w a) l))
      where E = P′.upper-exact F xs (copies d w us) (all-copies xs us U)

    lower-when : (singles xs ≡ total w us + pairs xs) ⇔ ((a : A) → Weighs a → Two xs a)
    lower-when = (λ e a l → copy-two xs a l (fst E (trans e (cong (_+ pairs xs) (sym (mass-of us)))) (a , 0)))
               , λ h → trans (snd E λ (a , k) → two-copy xs a k λ l → h a (one k (w a) l)) (cong (_+ pairs xs) (mass-of us))
      where E = P′.lower-exact xs (copies d w us) (all-copies xs us U)

    corrected-when : (Q : Plan n) → (singles xs + triples Q xs ≡ total w us + pairs xs) ⇔ ((a : A) → Weighs a → Linked Q xs a)
    corrected-when Q = (λ e a l → copy-linked Q xs a l (fst E (trans e (cong (_+ pairs xs) (sym (mass-of us)))) (a , 0)))
                     , λ h → trans (snd E λ (a , k) → linked-copy Q xs a k λ l → h a (one k (w a) l)) (cong (_+ pairs xs) (mass-of us))
      where E = T′.corrected-exact Q xs (copies d w us) (all-copies xs us U)

    corrected-is-mass : (Q : Plan n) → ((a : A) → Weighs a → Linked Q xs a) → corrected Q xs ≡ total w us
    corrected-is-mass Q h = trans (T′.corrected-right Q xs (copies d w us) (all-copies xs us U) λ (a , k) → linked-copy Q xs a k λ l → h a (one k (w a) l)) (mass-of us)
