{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C, how many bits of keys are compared. CA31C's lookup compares the key of a choice
-- with the key of each decision, bit by bit, until one is the same. The index reads
-- the bits of the key once, however many decisions there are, and a new decision reads them
-- once for each side.
--
-- Both hunts pass the same choices. For the index, `spent` counts the bits that are read, and
-- it has a limit: three times the longest key, for each choice that is passed.
--
-- This counts what the model's functions do. The compiled program makes the index of the
-- other side only if a later probe comes to it, so it may read fewer.
module CA32C.Cost where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; find)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Size using (+-mono)
open import CA15E.Assignments using (Assignment)
open import CA15E.Sound using (Each; each-++)
open import CA19G.Index using (Index; none; node; insert)
import CA31Q.Bound as Bound
open import CA22L.Cost using (Once)
open import CA32C.Indexed
open import CA32C.Same using (Knows-as; one-more)

------------------------------------------------------------------------
-- 1. One lookup

long : ID → Nat
long []      = 0
long (_ ∷ i) = suc (long i)

-- The bits that `sameID` compares
compared : ID → ID → Nat
compared (false ∷ i) (false ∷ j) = suc (compared i j)
compared (true ∷ i)  (true ∷ j)  = suc (compared i j)
compared (false ∷ i) (true ∷ j)  = 1
compared (true ∷ i)  (false ∷ j) = 1
compared _           _           = 0

-- The list: with one key after the other, until one is the same
list-reads : ID → Decisions → Nat
list-reads i []            = 0
list-reads i ((j , _) ∷ δ) = compared i j + by (sameID i j)
  where
  by : Bool → Nat
  by true  = 0
  by false = list-reads i δ

-- The index: down the path of the key, as far as there is one
find-reads : ID → Index Bool → Nat
find-reads []          t            = 0
find-reads (_ ∷ i)     none         = 0
find-reads (false ∷ i) (node _ l r) = suc (find-reads i l)
find-reads (true ∷ i)  (node _ l r) = suc (find-reads i r)

find-low : (i : ID) (t : Index Bool) → find-reads i t ≤ long i
find-low []          t            = tt
find-low (_ ∷ i)     none         = tt
find-low (false ∷ i) (node _ l r) = find-low i l
find-low (true ∷ i)  (node _ l r) = find-low i r

compared-low : (i j : ID) → compared i j ≤ long i
compared-low []          j           = tt
compared-low (false ∷ i) []          = tt
compared-low (true ∷ i)  []          = tt
compared-low (false ∷ i) (false ∷ j) = compared-low i j
compared-low (true ∷ i)  (true ∷ j)  = compared-low i j
compared-low (false ∷ i) (true ∷ j)  = tt
compared-low (true ∷ i)  (false ∷ j) = tt

how-many : Decisions → Nat
how-many []      = 0
how-many (_ ∷ δ) = suc (how-many δ)

-- For the list the limit grows with the decisions.
list-low : (i : ID) (δ : Decisions) → list-reads i δ ≤ how-many δ * long i
list-low i []            = tt
list-low i ((j , _) ∷ δ) with sameID i j
... | true  = +-mono (compared i j) (long i) 0 (how-many δ * long i) (compared-low i j) tt
... | false = +-mono (compared i j) (long i) (list-reads i δ) (how-many δ * long i) (compared-low i j) (list-low i δ)

------------------------------------------------------------------------
-- 2. A probe and a hunt

private variable
  A : Set

module _ (g : Assignment) where

  -- The choices that a probe passes, and the bits that it reads: the lookup, and for an open
  -- key the two new indexes. This goes the way of `Indexed.probe`.
  passes    : Index Bool → Tree A → Nat → Nat
  passes-by : Maybe Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat
  passes-to : Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat
  passes t T              zero    = 0
  passes t (ret _)        (suc m) = 0
  passes t fail           (suc m) = 0
  passes t (choice i l r) (suc m) = suc (passes-by (known i t) t i l r m)
  passes-by (just false) t i l r m = passes t l (suc m)
  passes-by (just true)  t i l r m = passes t r (suc m)
  passes-by nothing      t i l r m = passes-to (g i) t i l r m
  passes-to false t i l r m = passes (insert i false t) l m
  passes-to true  t i l r m = passes (insert i true t) r m

  spent    : Index Bool → Tree A → Nat → Nat
  spent-by : Maybe Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat
  spent-to : Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat
  spent t T              zero    = 0
  spent t (ret _)        (suc m) = 0
  spent t fail           (suc m) = 0
  spent t (choice i l r) (suc m) = find-reads i t + spent-by (known i t) t i l r m
  spent-by (just false) t i l r m = spent t l (suc m)
  spent-by (just true)  t i l r m = spent t r (suc m)
  spent-by nothing      t i l r m = (long i + long i) + spent-to (g i) t i l r m
  spent-to false t i l r m = spent (insert i false t) l m
  spent-to true  t i l r m = spent (insert i true t) r m

  -- The same for the list, where a new decision reads nothing
  list-spent    : Decisions → Tree A → Nat → Nat
  list-spent-by : Maybe Bool → Decisions → ID → Tree A → Tree A → Nat → Nat
  list-spent-to : Bool → Decisions → ID → Tree A → Tree A → Nat → Nat
  list-spent δ T              zero    = 0
  list-spent δ (ret _)        (suc m) = 0
  list-spent δ fail           (suc m) = 0
  list-spent δ (choice i l r) (suc m) = list-reads i δ + list-spent-by (decided i δ) δ i l r m
  list-spent-by (just false) δ i l r m = list-spent δ l (suc m)
  list-spent-by (just true)  δ i l r m = list-spent δ r (suc m)
  list-spent-by nothing      δ i l r m = list-spent-to (g i) δ i l r m
  list-spent-to false δ i l r m = list-spent ((i , false) ∷ δ) l m
  list-spent-to true  δ i l r m = list-spent ((i , true) ∷ δ) r m

  -- What a hunt adds up, with one of the counts for a probe
  over    : (Index Bool → Tree A → Nat → Nat) → Nat → List (Place A) → Nat
  over-by : (Index Bool → Tree A → Nat → Nat) → Nat → List (Place A) → Come A → Nat
  over f n       []                 = 0
  over f zero    (_ ∷ _)            = 0
  over f (suc n) (place t T p ∷ os) = f t T p + over-by f n os (probe g t T p)
  over-by f n os (to-path _) = 0
  over-by f n os (past left) = over f n (os ++ left)

  ------------------------------------------------------------------------
  -- 3. Both hunts pass the same choices (the count for the list is CA31Q's).

  module _ {A : Set} (js : List ID) (once : Once js) where

    private
      by-list = Bound.passes {A = A} js once 0 g

    same-passes : (t : Index Bool) (δ : Decisions) → Knows-as t δ → (T : Tree A) (p : Nat) → passes t T p ≡ by-list δ T p
    same-by : (c : Maybe Bool) (t : Index Bool) (δ : Decisions) → Knows-as t δ → (i : ID) (l r : Tree A) (m : Nat) → passes-by c t i l r m ≡ Bound.passes-by js once 0 g c δ i l r m
    same-to : (b : Bool) (t : Index Bool) (δ : Decisions) → Knows-as t δ → (i : ID) (l r : Tree A) (m : Nat) → passes-to b t i l r m ≡ Bound.passes-to js once 0 g b δ i l r m
    same-passes t δ h T              zero    = refl
    same-passes t δ h (ret _)        (suc m) = refl
    same-passes t δ h fail           (suc m) = refl
    same-passes t δ h (choice i l r) (suc m) = cong suc (trans (cong (λ c → passes-by c t i l r m) (h i)) (same-by (decided i δ) t δ h i l r m))
    same-by (just false) t δ h i l r m = same-passes t δ h l (suc m)
    same-by (just true)  t δ h i l r m = same-passes t δ h r (suc m)
    same-by nothing      t δ h i l r m = same-to (g i) t δ h i l r m
    same-to false t δ h i l r m = same-passes (insert i false t) ((i , false) ∷ δ) (one-more t δ h i false) l m
    same-to true  t δ h i l r m = same-passes (insert i true t) ((i , true) ∷ δ) (one-more t δ h i true) r m

  ------------------------------------------------------------------------
  -- 4. The limit for the index. No key of the tree is longer than `w`.

  Short : Nat → Tree A → Set
  Short w (ret _)        = ⊤
  Short w fail           = ⊤
  Short w (choice i l r) = (long i ≤ w) × (Short w l × Short w r)

  module _ (w : Nat) where

    -- For one choice
    three : Nat
    three = w + (w + w)

    spent-low : (t : Index Bool) (T : Tree A) (p : Nat) → Short w T → spent t T p ≤ passes t T p * three
    by-low    : (c : Maybe Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → long i ≤ w → Short w l → Short w r → spent-by c t i l r m ≤ (w + w) + passes-by c t i l r m * three
    to-low    : (b : Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → Short w l → Short w r → spent-to b t i l r m ≤ passes-to b t i l r m * three
    spent-low t T              zero    s = tt
    spent-low t (ret _)        (suc m) s = tt
    spent-low t fail           (suc m) s = tt
    spent-low t (choice i l r) (suc m) (h , sl , sr) = subst (find-reads i t + spent-by (known i t) t i l r m ≤_) (sym (moved w (w + w) _))
      (+-mono (find-reads i t) w _ _ (≤-trans (find-reads i t) (long i) w (find-low i t) h) (by-low (known i t) t i l r m h sl sr))
      where
      moved : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
      moved zero    b c = refl
      moved (suc a) b c = cong suc (moved a b c)
    by-low (just false) t i l r m h sl sr = +-mono 0 (w + w) (spent t l (suc m)) _ tt (spent-low t l (suc m) sl)
    by-low (just true)  t i l r m h sl sr = +-mono 0 (w + w) (spent t r (suc m)) _ tt (spent-low t r (suc m) sr)
    by-low nothing      t i l r m h sl sr = +-mono (long i + long i) (w + w) (spent-to (g i) t i l r m) _ (+-mono (long i) w (long i) w h h) (to-low (g i) t i l r m sl sr)
    to-low false t i l r m sl sr = spent-low (insert i false t) l m sl
    to-low true  t i l r m sl sr = spent-low (insert i true t) r m sr

    -- What a probe leaves is as short.
    Short-part : Place A → Set
    Short-part o = Short w (Place.below o)

    Leaves : Come A → Set
    Leaves (to-path _) = ⊤
    Leaves (past os)   = Each Short-part os

    private
      and-leaves : (o : Place A) (c : Come A) → Short-part o → Leaves c → Leaves (and-other g o c)
      and-leaves o (to-path _) s k = tt
      and-leaves o (past os)   s k = s , k

    leaves    : (t : Index Bool) (T : Tree A) (p : Nat) → Short w T → Leaves (probe g t T p)
    leaves-by : (c : Maybe Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → Short w l → Short w r → Leaves (chosen g c t i l r m)
    leaves-to : (b : Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → Short w l → Short w r → Leaves (guided g b t i l r m)
    leaves t T              zero    s = tt
    leaves t (ret _)        (suc m) s = tt
    leaves t fail           (suc m) s = tt
    leaves t (choice i l r) (suc m) (_ , sl , sr) = leaves-by (known i t) t i l r m sl sr
    leaves-by (just false) t i l r m sl sr = leaves t l (suc m) sl
    leaves-by (just true)  t i l r m sl sr = leaves t r (suc m) sr
    leaves-by nothing      t i l r m sl sr = leaves-to (g i) t i l r m sl sr
    leaves-to false t i l r m sl sr = and-leaves _ (probe g (insert i false t) l m) sr (leaves (insert i false t) l m sl)
    leaves-to true  t i l r m sl sr = and-leaves _ (probe g (insert i true t) r m) sl (leaves (insert i true t) r m sr)

    -- A whole hunt, for every number of probes
    hunt-spent : (n : Nat) (os : List (Place A)) → Each Short-part os → over spent n os ≤ over passes n os * three
    hunt-spent n       []                 _        = tt
    hunt-spent zero    (_ ∷ _)            _        = tt
    hunt-spent (suc n) (place t T p ∷ os) (s , ss) =
      subst (spent t T p + over-by spent n os (probe g t T p) ≤_) (sym (shared (passes t T p) (over-by passes n os (probe g t T p))))
        (+-mono (spent t T p) (passes t T p * three) _ _ (spent-low t T p s) (by (probe g t T p) (leaves t T p s)))
      where
      shared : (a b : Nat) → (a + b) * three ≡ a * three + b * three
      shared zero    b = refl
      shared (suc a) b = trans (cong (three +_) (shared a b)) (sym (moved three (a * three) (b * three)))
        where
        moved : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
        moved zero    b c = refl
        moved (suc a) b c = cong suc (moved a b c)
      by : (c : Come _) → Leaves c → over-by spent n os c ≤ over-by passes n os c * three
      by (to-path _) _ = tt
      by (past left) k = hunt-spent n (os ++ left) (each-++ os ss k)
