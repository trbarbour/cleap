{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35G, the theorems, for all blocks, finite lists of terms and numbers of members.
--
-- * No triple is in the agenda twice, whatever its members' order (2). So no budget pays twice for one.
-- * A budget can be split in any way (5). It never pays for more than the agenda has.
-- * With the whole agenda done, the limits are CA34G's: the better lower one of the two forests in each term, and the upper one by its own forest (6).
-- * Before that, each term's lower limit only rises, and the upper ones stay (4). So `ENCLOSES` holds at every point (7).
module CA35G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA18H.Lists using (total)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; ≤-same ; ≤-more ; +-zero ; +-assoc ; +-comm ; *-plus ; plus)
open import CA27F.Exact using (Shows ; Lists ; joint-exact)
open import CA27F.Union using (Block ; joint)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Grow using (plan ; everyone ; each)
open import CA30E.Plan using (Plan ; in-order ; forest-of)
open import CA30R.Ledger using (larger)
open import CA31G.OfBlocks using (module Tuples)
open import CA33G.Sum using (Terms ; weighs ; map) renaming (upper-limit to sum-upper)
open import CA34G.Exact using (triple-right ; masses-alike ; never-above) renaming (ENCLOSES to all-enclose)
open import CA34G.Forests renaming (tested to all-tested)
open import CA35G.Refining

private variable
  j m n : Nat

------------------------------------------------------------------------
-- 1. Members and triples

private
  pair-is : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
  pair-is refl refl = refl

  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true  b e = refl , e
  both-true false b ()

-- The order of members, and triples that are in order. For three different members there is only one such order.
Before : Var n → Var n → Set
Before a b = not-after a b ≡ true

Rising : Three n → Set
Rising (three-of a b c) = Before a b × Before b c

private
  other-way : (a b : Var n) → not-after a b ≡ false → Before b a
  other-way {n = suc n} (inl _) b       ()
  other-way {n = suc n} (inr a) (inl _) e = refl
  other-way {n = suc n} (inr a) (inr b) e = other-way a b e

  before-trans : (a b c : Var n) → Before a b → Before b c → Before a c
  before-trans {n = suc n} (inl _) b       c       p q = refl
  before-trans {n = suc n} (inr a) (inl _) c       () q
  before-trans {n = suc n} (inr a) (inr b) (inl _) p ()
  before-trans {n = suc n} (inr a) (inr b) (inr c) p q = before-trans a b c p q

  -- After the first two steps the last member isn't before the others. The third step doesn't touch it.
  Last : Three n → Set
  Last (three-of a b c) = Before a c × Before b c

  one-step : (w : Three n) → Before (a (first-two w)) (b (first-two w))
  one-step (three-of a b c) = by (not-after a b) refl
    where
    by : (d : Bool) → not-after a b ≡ d → Before (Three.a (if-so d (three-of a b c) (three-of b a c))) (Three.b (if-so d (three-of a b c) (three-of b a c)))
    by true  e = e
    by false e = other-way a b e

  two-steps : (w : Three n) → Before (a w) (b w) → Last (last-two w)
  two-steps (three-of a b c) h = by (not-after b c) refl
    where
    by : (d : Bool) → not-after b c ≡ d → Last (if-so d (three-of a b c) (three-of a c b))
    by true  e = before-trans a b c h e , e
    by false e = h , other-way b c e

  three-steps : (w : Three n) → Last w → Rising (first-two w)
  three-steps (three-of a b c) (p , q) = by (not-after a b) refl
    where
    by : (d : Bool) → not-after a b ≡ d → Rising (if-so d (three-of a b c) (three-of b a c))
    by true  e = e , q
    by false e = other-way a b e , p

in-order-now : (w : Three n) → Rising (sorted w)
in-order-now w = three-steps (last-two (first-two w)) (two-steps (first-two w) (one-step w))

-- A number that doesn't look at the order of the members
record Alike (v : Three n → Nat) : Set where
  constructor alike
  field
    front : (a b c : Var n) → v (three-of a b c) ≡ v (three-of b a c)
    back  : (a b c : Var n) → v (three-of a b c) ≡ v (three-of a c b)

sorted-same : (v : Three n → Nat) → Alike v → (w : Three n) → v (sorted w) ≡ v w
sorted-same v (alike front back) w = trans (f (last-two (first-two w))) (trans (l (first-two w)) (f w))
  where
  pick : (d : Bool) {x y : Three _} → v y ≡ v x → v (if-so d x y) ≡ v x
  pick true  e = refl
  pick false e = e
  f : (w : Three _) → v (first-two w) ≡ v w
  f (three-of a b c) = pick (not-after a b) (sym (front a b c))
  l : (w : Three _) → v (last-two w) ≡ v w
  l (three-of a b c) = pick (not-after b c) (sym (back a b c))

------------------------------------------------------------------------
-- 2. NO TRIPLE IS THERE TWICE

Every : (Item n → Set) → List (Item n) → Set
Every P []       = ⊤
Every P (i ∷ is) = P i × Every P is

Once : List (Item n) → Set
Once []       = ⊤
Once (i ∷ is) = Every (λ x → who i ≡ who x → ⊥) is × Once is

-- Each triple stands in order, and no two are the same.
Proper : List (Item n) → Set
Proper is = Once is × Every (λ i → Rising (who i)) is

private
  every-++ : {P : Item n → Set} (is js : List (Item n)) → Every P is → Every P js → Every P (is ++ js)
  every-++ []       js _        q = q
  every-++ (i ∷ is) js (p , ps) q = p , every-++ is js ps q

  once-++ : (is js : List (Item n)) → Once is → Once js → Every (λ i → Every (λ x → who i ≡ who x → ⊥) js) is → Once (is ++ js)
  once-++ []       js _        o _        = o
  once-++ (i ∷ is) js (h , hs) o (c , cs) = every-++ is js h c , once-++ is js hs o cs

  every-means : {P Q : Item n → Set} → ((i : Item n) → P i → Q i) → (is : List (Item n)) → Every P is → Every Q is
  every-means h []       _        = tt
  every-means h (i ∷ is) (p , ps) = h i p , every-means h is ps

  every-all : {P : Item n → Set} → ((i : Item n) → P i) → (is : List (Item n)) → Every P is
  every-all h []       = tt
  every-all h (i ∷ is) = h i , every-all h is

-- What holds for all names in order holds for all items of a table.
module _ {m : Nat} (P : Item m → Set) where
  every-one : (name : Var n → Three m) → (xs : Family (List Nat) n) → ((a : Var n) → P (item (name a) (at xs a))) → Every P (one-items name xs)
  every-one {n = zero}  name _         h = tt
  every-one {n = suc n} name (xs , us) h = h (inl tt) , every-one (λ a → name (inr a)) xs (λ a → h (inr a))

  every-two : (name : Var n → Var n → Three m) → (D : Duo (List Nat) n) → ((a b : Var n) → Before a b → P (item (name a b) (look-two a b D))) → Every P (two-items name D)
  every-two {n = zero}  name _        h = tt
  every-two {n = suc n} name (D , xs) h = every-++ (one-items (name (inl tt)) xs) _ (every-one (name (inl tt)) xs (λ b → h (inl tt) b refl)) (every-two (λ a b → name (inr a) (inr b)) D (λ a b → h (inr a) (inr b)))

  every-three : (name : Var n → Var n → Var n → Three m) → (T : Tri (List Nat) n) → ((a b c : Var n) → Before a b → Before b c → P (item (name a b c) (look-three a b c T))) → Every P (three-items name T)
  every-three {n = zero}  name _       h = tt
  every-three {n = suc n} name (T , D) h = every-++ (two-items (name (inl tt)) D) _ (every-two (name (inl tt)) D (λ b c → h (inl tt) b c refl)) (every-three (λ a b c → name (inr a) (inr b) (inr c)) T (λ a b c → h (inr a) (inr b) (inr c)))

private
  older : {a b : Var n} → _≡_ {A = Var (suc n)} (inr a) (inr b) → a ≡ b
  older {a = a} e = cong (λ { (inr x) → x ; (inl _) → a }) e

  not-newest : {b : Var n} → _≡_ {A = Var (suc n)} (inl tt) (inr b) → ⊥
  not-newest e = subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) e tt

-- Different places have different names.
module _ {m : Nat} where
  once-one : (name : Var n → Three m) → ((a b : Var n) → name a ≡ name b → a ≡ b) → (xs : Family (List Nat) n) → Once (one-items name xs)
  once-one {n = zero}  name h _         = tt
  once-one {n = suc n} name h (xs , us) = every-one _ (λ a → name (inr a)) xs (λ a e → not-newest (h (inl tt) (inr a) e)) , once-one (λ a → name (inr a)) (λ a b e → older (h (inr a) (inr b) e)) xs

  once-two : (name : Var n → Var n → Three m) → ((a b c d : Var n) → name a b ≡ name c d → (a ≡ c) × (b ≡ d)) → (D : Duo (List Nat) n) → Once (two-items name D)
  once-two {n = zero}  name h _        = tt
  once-two {n = suc n} name h (D , xs) = once-++ (one-items (name (inl tt)) xs) _
    (once-one (name (inl tt)) (λ a b e → snd (h (inl tt) a (inl tt) b e)) xs) (once-two (λ a b → name (inr a) (inr b)) (λ a b c d e → let p , q = h (inr a) (inr b) (inr c) (inr d) e in older p , older q) D)
    (every-one _ (name (inl tt)) xs (λ b → every-two _ (λ a b → name (inr a) (inr b)) D (λ c d _ e → not-newest (fst (h (inl tt) b (inr c) (inr d) e)))))

  once-three : (name : Var n → Var n → Var n → Three m) → ((a b c d e f : Var n) → name a b c ≡ name d e f → (a ≡ d) × ((b ≡ e) × (c ≡ f))) → (T : Tri (List Nat) n) → Once (three-items name T)
  once-three {n = zero}  name h _       = tt
  once-three {n = suc n} name h (T , D) = once-++ (two-items (name (inl tt)) D) _
    (once-two (name (inl tt)) (λ a b c d e → snd (h (inl tt) a b (inl tt) c d e)) D)
    (once-three (λ a b c → name (inr a) (inr b) (inr c)) (λ a b c d e f g → let p , (q , r) = h (inr a) (inr b) (inr c) (inr d) (inr e) (inr f) g in older p , (older q , older r)) T)
    (every-two _ (name (inl tt)) D (λ b c _ → every-three _ (λ a b c → name (inr a) (inr b) (inr c)) T (λ d e f _ _ g → not-newest (fst (h (inl tt) b c (inr d) (inr e) (inr f) g)))))

private
  -- Something stands there.
  Full : List Nat → Set
  Full []      = ⊥
  Full (_ ∷ _) = ⊤

  -- After a change at one place, each other place has what it had. That one is empty after `clear`.
  other-two : (f : List Nat → List Nat) (a b c d : Var n) (D : Duo (List Nat) n) → (look-two c d (at-two f a b D) ≡ look-two c d D) ⊎ (look-two c d (at-two f a b D) ≡ f (look-two c d D))
  other-one : (f : List Nat → List Nat) (a c : Var n) (xs : Family (List Nat) n) → (at (at-one f a xs) c ≡ at xs c) ⊎ (at (at-one f a xs) c ≡ f (at xs c))
  other-one {n = suc n} f (inl _) (inl _) xs       = inr refl
  other-one {n = suc n} f (inl _) (inr _) xs       = inl refl
  other-one {n = suc n} f (inr _) (inl _) xs       = inl refl
  other-one {n = suc n} f (inr a) (inr c) (xs , _) = other-one f a c xs
  other-two {n = suc n} f (inl _) b       (inl _) d       (D , xs) = other-one f b d xs
  other-two {n = suc n} f (inl _) b       (inr _) (inl _) D        = inl refl
  other-two {n = suc n} f (inl _) b       (inr _) (inr _) D        = inl refl
  other-two {n = suc n} f (inr _) (inl _) c       d       D        = inl refl
  other-two {n = suc n} f (inr _) (inr _) (inl _) d       D        = inl refl
  other-two {n = suc n} f (inr _) (inr _) (inr _) (inl _) D        = inl refl
  other-two {n = suc n} f (inr a) (inr b) (inr c) (inr d) (D , _)  = other-two f a b c d D

  other-three : (f : List Nat → List Nat) (a b c x y z : Var n) (T : Tri (List Nat) n) → (look-three x y z (at-three f a b c T) ≡ look-three x y z T) ⊎ (look-three x y z (at-three f a b c T) ≡ f (look-three x y z T))
  other-three {n = suc n} f (inl _) b       c       (inl _) y       z       (T , D) = other-two f b c y z D
  other-three {n = suc n} f (inl _) b       c       (inr _) (inl _) z       T       = inl refl
  other-three {n = suc n} f (inl _) b       c       (inr _) (inr _) (inl _) T       = inl refl
  other-three {n = suc n} f (inl _) b       c       (inr _) (inr _) (inr _) T       = inl refl
  other-three {n = suc n} f (inr _) (inl _) c       x       y       z       T       = inl refl
  other-three {n = suc n} f (inr _) (inr _) (inl _) x       y       z       T       = inl refl
  other-three {n = suc n} f (inr _) (inr _) (inr _) (inl _) y       z       T       = inl refl
  other-three {n = suc n} f (inr _) (inr _) (inr _) (inr _) (inl _) z       T       = inl refl
  other-three {n = suc n} f (inr _) (inr _) (inr _) (inr _) (inr _) (inl _) T       = inl refl
  other-three {n = suc n} f (inr a) (inr b) (inr c) (inr x) (inr y) (inr z) (T , _) = other-three f a b c x y z T

  own-one : (f : List Nat → List Nat) (a : Var n) (xs : Family (List Nat) n) → at (at-one f a xs) a ≡ f (at xs a)
  own-one {n = suc n} f (inl _) xs       = refl
  own-one {n = suc n} f (inr a) (xs , _) = own-one f a xs

  own-two : (f : List Nat → List Nat) (a b : Var n) → Before a b → (D : Duo (List Nat) n) → look-two a b (at-two f a b D) ≡ f (look-two a b D)
  own-two {n = suc n} f (inl _) b       p (D , xs) = own-one f b xs
  own-two {n = suc n} f (inr a) (inr b) p (D , _)  = own-two f a b p D
  own-two {n = suc n} f (inr a) (inl _) () D

  own-three : (f : List Nat → List Nat) (a b c : Var n) → Before a b → Before b c → (T : Tri (List Nat) n) → look-three a b c (at-three f a b c T) ≡ f (look-three a b c T)
  own-three {n = suc n} f (inl _) b       c       p q (T , D) = own-two f b c q D
  own-three {n = suc n} f (inr a) (inr b) (inr c) p q (T , _) = own-three f a b c p q T
  own-three {n = suc n} f (inr a) (inr b) (inl _) p () T
  own-three {n = suc n} f (inr a) (inl _) c       () q T

  -- What is still full was full before, and is another place.
  still-full : (w x : Three n) → Rising w → (T : Tri (List Nat) n) → Full (look x (clear w T)) → Full (look x T) × (w ≡ x → ⊥)
  still-full w@(three-of a b c) x@(three-of d e f) (p , q) T h = by (other-three (λ _ → []) a b c d e f T) , λ g → subst Full (own-three (λ _ → []) a b c p q T) (subst (λ y → Full (look y (clear w T))) (sym g) h)
    where
    by : (look x (clear w T) ≡ look x T) ⊎ (look x (clear w T) ≡ []) → Full (look x T)
    by (inl g) = subst Full g h
    by (inr g) = ⊥-elim (subst Full g h)

  every-filled : {P : Item n → Set} (is : List (Item n)) → Every P is → Every (λ i → P i × Full (uses i)) (filled is)
  every-filled []                       _        = tt
  every-filled (item w [] ∷ is)         (p , ps) = every-filled is ps
  every-filled (item w (u ∷ us) ∷ is) (p , ps) = (p , tt) , every-filled is ps

  once-filled : (is : List (Item n)) → Once is → Once (filled is)
  once-filled []                     _        = tt
  once-filled (item w [] ∷ is)       (h , hs) = once-filled is hs
  once-filled (item w (u ∷ us) ∷ is) (h , hs) = every-means (λ _ → fst) (filled is) (every-filled is h) , once-filled is hs

  same-names : (a b c d e f : Var n) → three-of a b c ≡ three-of d e f → (a ≡ d) × ((b ≡ e) × (c ≡ f))
  same-names a b c d e f g = cong Three.a g , (cong Three.b g , cong Three.c g)

  -- Each item of the list stands in order and is in the table still, and no two are the same.
  collects : (ws : List (Three n)) (T : Tri (List Nat) n) → Once (collected ws T) × Every (λ i → Rising (who i) × Full (look (who i) T)) (collected ws T)
  collects []       T = once-filled _ (once-three three-of same-names T)
    , every-means (λ { i ((r , e) , f) → r , subst Full (sym e) f }) _ (every-filled _ (every-three (λ i → Rising (who i) × (look (who i) T ≡ uses i)) three-of T (λ a b c p q → (p , q) , refl)))
  collects (w ∷ ws) T = by (look (sorted w) T) refl
    where
    r = in-order-now w
    later = collects ws (clear (sorted w) T)
    by : (us : List Nat) → look (sorted w) T ≡ us → Once (next (sorted w) us ws T) × Every (λ i → Rising (who i) × Full (look (who i) T)) (next (sorted w) us ws T)
    by []       e = collects ws T
    by (u ∷ us) e = (every-means (λ { i (_ , f) → snd (still-full (sorted w) (who i) r T f) }) _ (snd later) , fst later)
                  , ((r , subst Full (sym e) tt) , every-means (λ { i (p , f) → p , fst (still-full (sorted w) (who i) r T f) }) _ (snd later))

ONLY-ONCE : (Ps : List (Plan 0 n)) → Proper (agenda Ps)
ONLY-ONCE Ps = fst (collects (all-asked Ps) (marks Ps)) , every-means (λ _ → fst) (agenda Ps) (snd (collects (all-asked Ps) (marks Ps)))

------------------------------------------------------------------------
-- 3. SUMS OVER THE AGENDA are the sums that CA34G takes along the forests.

-- c picks how often one forest asks, and v is one term's mass.
amount : (List Nat → Nat) → (Three n → Nat) → List (Item n) → Nat
amount c v []       = 0
amount c v (i ∷ is) = c (uses i) * v (who i) + amount c v is

sum-of : (Three n → Nat) → List (Three n) → Nat
sum-of v []       = 0
sum-of v (w ∷ ws) = v w + sum-of v ws

private
  amount-++ : (c : List Nat → Nat) (v : Three n → Nat) (is js : List (Item n)) → amount c v (is ++ js) ≡ amount c v is + amount c v js
  amount-++ c v []       js = refl
  amount-++ c v (i ∷ is) js = trans (cong (c (uses i) * v (who i) +_) (amount-++ c v is js)) (sym (+-assoc (c (uses i) * v (who i)) (amount c v is) (amount c v js)))

  swap-front : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap-front a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  -- One place of the table changes: c finds e more there.
  module Changed {m : Nat} (c : List Nat → Nat) (v : Three m → Nat) (f : List Nat → List Nat) (e : Nat) (h : (us : List Nat) → c (f us) ≡ e + c us) where

    in-one : (name : Var n → Three m) (a : Var n) (xs : Family (List Nat) n) → amount c v (one-items name (at-one f a xs)) ≡ e * v (name a) + amount c v (one-items name xs)
    in-one {n = suc n} name (inl tt) (xs , us) = trans (cong (λ u → u * v (name (inl tt)) + r) (h us)) (trans (cong (_+ r) (*-plus e (c us) (v (name (inl tt))))) (+-assoc (e * v (name (inl tt))) (c us * v (name (inl tt))) r))
      where r = amount c v (one-items (λ a → name (inr a)) xs)
    in-one {n = suc n} name (inr a)  (xs , us) = trans (cong (c us * v (name (inl tt)) +_) (in-one (λ a → name (inr a)) a xs)) (swap-front (c us * v (name (inl tt))) (e * v (name (inr a))) _)

    private
      in-left : (is js ks : List (Item m)) (d : Nat) → amount c v is ≡ d + amount c v js → amount c v (is ++ ks) ≡ d + amount c v (js ++ ks)
      in-left is js ks d g = trans (amount-++ c v is ks) (trans (cong (_+ amount c v ks) g) (trans (+-assoc d (amount c v js) (amount c v ks)) (cong (d +_) (sym (amount-++ c v js ks)))))

      in-right : (is js ks : List (Item m)) (d : Nat) → amount c v is ≡ d + amount c v js → amount c v (ks ++ is) ≡ d + amount c v (ks ++ js)
      in-right is js ks d g = trans (amount-++ c v ks is) (trans (cong (amount c v ks +_) g) (trans (swap-front (amount c v ks) d (amount c v js)) (cong (d +_) (sym (amount-++ c v ks js)))))

    in-two : (name : Var n → Var n → Three m) (a b : Var n) → Before a b → (D : Duo (List Nat) n) → amount c v (two-items name (at-two f a b D)) ≡ e * v (name a b) + amount c v (two-items name D)
    in-two {n = suc n} name (inl tt) b       p (D , xs) = in-left (one-items (name (inl tt)) (at-one f b xs)) (one-items (name (inl tt)) xs) (two-items (λ a b → name (inr a) (inr b)) D) (e * v (name (inl tt) b)) (in-one (name (inl tt)) b xs)
    in-two {n = suc n} name (inr a)  (inr b) p (D , xs) = in-right (two-items (λ a b → name (inr a) (inr b)) (at-two f a b D)) (two-items (λ a b → name (inr a) (inr b)) D) (one-items (name (inl tt)) xs) (e * v (name (inr a) (inr b))) (in-two (λ a b → name (inr a) (inr b)) a b p D)
    in-two {n = suc n} name (inr a)  (inl _) () D

    in-three : (name : Var n → Var n → Var n → Three m) (x y z : Var n) → Before x y → Before y z → (T : Tri (List Nat) n)
             → amount c v (three-items name (at-three f x y z T)) ≡ e * v (name x y z) + amount c v (three-items name T)
    in-three {n = suc n} name (inl tt) y       z       p q (T , D) = in-left (two-items (name (inl tt)) (at-two f y z D)) (two-items (name (inl tt)) D) (three-items (λ a b c → name (inr a) (inr b) (inr c)) T) (e * v (name (inl tt) y z)) (in-two (name (inl tt)) y z q D)
    in-three {n = suc n} name (inr x)  (inr y) (inr z) p q (T , D) = in-right (three-items (λ a b c → name (inr a) (inr b) (inr c)) (at-three f x y z T)) (three-items (λ a b c → name (inr a) (inr b) (inr c)) T) (two-items (name (inl tt)) D) (e * v (name (inr x) (inr y) (inr z))) (in-three (λ a b c → name (inr a) (inr b) (inr c)) x y z p q T)
    in-three {n = suc n} name (inr x)  (inr y) (inl _) p () T
    in-three {n = suc n} name (inr x)  (inl _) z       () q T

  -- One place is emptied. What c found there is missing after that.
  module Emptied {m : Nat} (c : List Nat → Nat) (nought : c [] ≡ 0) (v : Three m → Nat) where

    out-one : (name : Var n → Three m) (a : Var n) (xs : Family (List Nat) n) → amount c v (one-items name xs) ≡ c (at xs a) * v (name a) + amount c v (one-items name (at-one (λ _ → []) a xs))
    out-one {n = suc n} name (inl tt) (xs , us) = cong (λ u → c us * v (name (inl tt)) + (u * v (name (inl tt)) + amount c v (one-items (λ a → name (inr a)) xs))) (sym nought)
    out-one {n = suc n} name (inr a)  (xs , us) = trans (cong (c us * v (name (inl tt)) +_) (out-one (λ a → name (inr a)) a xs)) (swap-front (c us * v (name (inl tt))) (c (at xs a) * v (name (inr a))) _)

    private
      out-left : (is js ks : List (Item m)) (d : Nat) → amount c v is ≡ d + amount c v js → amount c v (is ++ ks) ≡ d + amount c v (js ++ ks)
      out-left is js ks d g = trans (amount-++ c v is ks) (trans (cong (_+ amount c v ks) g) (trans (+-assoc d (amount c v js) (amount c v ks)) (cong (d +_) (sym (amount-++ c v js ks)))))

      out-right : (is js ks : List (Item m)) (d : Nat) → amount c v is ≡ d + amount c v js → amount c v (ks ++ is) ≡ d + amount c v (ks ++ js)
      out-right is js ks d g = trans (amount-++ c v ks is) (trans (cong (amount c v ks +_) g) (trans (swap-front (amount c v ks) d (amount c v js)) (cong (d +_) (sym (amount-++ c v ks js)))))

    out-two : (name : Var n → Var n → Three m) (a b : Var n) → Before a b → (D : Duo (List Nat) n) → amount c v (two-items name D) ≡ c (look-two a b D) * v (name a b) + amount c v (two-items name (at-two (λ _ → []) a b D))
    out-two {n = suc n} name (inl tt) b       p (D , xs) = out-left (one-items (name (inl tt)) xs) (one-items (name (inl tt)) (at-one (λ _ → []) b xs)) (two-items (λ a b → name (inr a) (inr b)) D) (c (at xs b) * v (name (inl tt) b)) (out-one (name (inl tt)) b xs)
    out-two {n = suc n} name (inr a)  (inr b) p (D , xs) = out-right (two-items (λ a b → name (inr a) (inr b)) D) (two-items (λ a b → name (inr a) (inr b)) (at-two (λ _ → []) a b D)) (one-items (name (inl tt)) xs) (c (look-two a b D) * v (name (inr a) (inr b))) (out-two (λ a b → name (inr a) (inr b)) a b p D)
    out-two {n = suc n} name (inr a)  (inl _) () D

    out-three : (name : Var n → Var n → Var n → Three m) (x y z : Var n) → Before x y → Before y z → (T : Tri (List Nat) n)
              → amount c v (three-items name T) ≡ c (look-three x y z T) * v (name x y z) + amount c v (three-items name (at-three (λ _ → []) x y z T))
    out-three {n = suc n} name (inl tt) y       z       p q (T , D) = out-left (two-items (name (inl tt)) D) (two-items (name (inl tt)) (at-two (λ _ → []) y z D)) (three-items (λ a b c → name (inr a) (inr b) (inr c)) T) (c (look-two y z D) * v (name (inl tt) y z)) (out-two (name (inl tt)) y z q D)
    out-three {n = suc n} name (inr x)  (inr y) (inr z) p q (T , D) = out-right (three-items (λ a b c → name (inr a) (inr b) (inr c)) T) (three-items (λ a b c → name (inr a) (inr b) (inr c)) (at-three (λ _ → []) x y z T)) (two-items (name (inl tt)) D) (c (look-three x y z T) * v (name (inr x) (inr y) (inr z))) (out-three (λ a b c → name (inr a) (inr b) (inr c)) x y z p q T)
    out-three {n = suc n} name (inr x)  (inr y) (inl _) p () T
    out-three {n = suc n} name (inr x)  (inl _) z       () q T

  -- All places change: c finds there what d found before.
  module Everywhere {m : Nat} (c d : List Nat → Nat) (v : Three m → Nat) (f : List Nat → List Nat) (h : (us : List Nat) → c (f us) ≡ d us) where

    all-one : (name : Var n → Three m) (xs : Family (List Nat) n) → amount c v (one-items name (each f xs)) ≡ amount d v (one-items name xs)
    all-one {n = zero}  name _         = refl
    all-one {n = suc n} name (xs , us) = plus (cong (_* v (name (inl tt))) (h us)) (all-one (λ a → name (inr a)) xs)

    both-parts : (is js ks ls : List (Item m)) → amount c v is ≡ amount d v js → amount c v ks ≡ amount d v ls → amount c v (is ++ ks) ≡ amount d v (js ++ ls)
    both-parts is js ks ls p q = trans (amount-++ c v is ks) (trans (plus p q) (sym (amount-++ d v js ls)))

    all-two : (name : Var n → Var n → Three m) (D : Duo (List Nat) n) → amount c v (two-items name (duo-each f D)) ≡ amount d v (two-items name D)
    all-two {n = zero}  name _        = refl
    all-two {n = suc n} name (D , xs) = both-parts (one-items (name (inl tt)) (each f xs)) (one-items (name (inl tt)) xs) (two-items (λ a b → name (inr a) (inr b)) (duo-each f D)) (two-items (λ a b → name (inr a) (inr b)) D) (all-one (name (inl tt)) xs) (all-two (λ a b → name (inr a) (inr b)) D)

    all-three : (name : Var n → Var n → Var n → Three m) (T : Tri (List Nat) n) → amount c v (three-items name (tri-each f T)) ≡ amount d v (three-items name T)
    all-three {n = zero}  name _       = refl
    all-three {n = suc n} name (T , D) = both-parts (two-items (name (inl tt)) (duo-each f D)) (two-items (name (inl tt)) D) (three-items (λ a b c → name (inr a) (inr b) (inr c)) (tri-each f T)) (three-items (λ a b c → name (inr a) (inr b) (inr c)) T) (all-two (name (inl tt)) D) (all-three (λ a b c → name (inr a) (inr b) (inr c)) T)

  table-sum : (List Nat → Nat) → (Three n → Nat) → Tri (List Nat) n → Nat
  table-sum c v T = amount c v (three-items three-of T)

  marked : (c : List Nat → Nat) (v : Three n → Nat) (e : Nat) → ((us : List Nat) → c (once-more us) ≡ e + c us) → (w : Three n) → Rising w → (T : Tri (List Nat) n) → table-sum c v (mark w T) ≡ e * v w + table-sum c v T
  marked c v e h (three-of x y z) (p , q) T = Changed.in-three c v once-more e h three-of x y z p q T

  all-first : (v : Three n → Nat) → Alike v → (ws : List (Three n)) (T : Tri (List Nat) n) → table-sum first v (mark-all ws T) ≡ sum-of v ws + table-sum first v T
  all-first v h []       T = refl
  all-first v h (w ∷ ws) T = trans (marked first v 1 (λ _ → refl) (sorted w) (in-order-now w) (mark-all ws T))
    (trans (plus (trans (+-zero (v (sorted w))) (sorted-same v h w)) (all-first v h ws T)) (sym (+-assoc (v w) (sum-of v ws) (table-sum first v T))))

  all-rest : (c : List Nat → Nat) (v : Three n → Nat) (ws : List (Three n)) (T : Tri (List Nat) n) → table-sum (λ us → c (rest us)) v (mark-all ws T) ≡ table-sum (λ us → c (rest us)) v T
  all-rest c v []       T = refl
  all-rest c v (w ∷ ws) T = trans (marked (λ us → c (rest us)) v 0 (λ _ → refl) (sorted w) (in-order-now w) (mark-all ws T)) (all-rest c v ws T)

  none-at-all : (v : Three n → Nat) (is : List (Item n)) → amount (λ _ → 0) v is ≡ 0
  none-at-all v []       = refl
  none-at-all v (i ∷ is) = none-at-all v is

  skipped-first : (us : List Nat) → first (skipped us) ≡ 0
  skipped-first []      = refl
  skipped-first (_ ∷ _) = refl

  skipped-rest : (us : List Nat) → rest (skipped us) ≡ us
  skipped-rest []      = refl
  skipped-rest (_ ∷ _) = refl

  sum-++ : (v : Three n → Nat) (ws xs : List (Three n)) → sum-of v (ws ++ xs) ≡ sum-of v ws + sum-of v xs
  sum-++ v []       xs = refl
  sum-++ v (w ∷ ws) xs = trans (cong (v w +_) (sum-++ v ws xs)) (sym (+-assoc (v w) (sum-of v ws) (sum-of v xs)))

-- For each forest, c picks its uses: the sum over the items is the sum over what it asks for. Then the same for the forests behind it.
Follows : (List Nat → List Nat) → List (Item n) → List (Plan 0 n) → Set
Follows {n} c is []       = ⊤
Follows {n} c is (P ∷ Ps) = ((v : Three n → Nat) → Alike v → amount (λ us → first (c us)) v is ≡ sum-of v (asked-by P)) × Follows (λ us → rest (c us)) is Ps

private
  -- Two lists with the same sums, whatever the forest
  carried : (is js : List (Item n)) (c d : List Nat → List Nat) → ((f : List Nat → Nat) → f [] ≡ 0 → (v : Three n → Nat) → amount (λ us → f (c us)) v is ≡ amount (λ us → f (d us)) v js) → (Ps : List (Plan 0 n)) → Follows d js Ps → Follows c is Ps
  carried is js c d h []       _        = tt
  carried is js c d h (P ∷ Ps) (e , es) = (λ v a → trans (h first refl v) (e v a)) , carried is js (λ us → rest (c us)) (λ us → rest (d us)) (λ f z v → h (λ us → f (rest us)) z v) Ps es

  table-follows : (Ps : List (Plan 0 n)) → Follows (λ us → us) (three-items three-of (marks Ps)) Ps
  table-follows []       = tt
  table-follows (P ∷ Ps) = (λ v a → trans (all-first v a (asked-by P) T) (trans (cong (sum-of v (asked-by P) +_) (trans (Everywhere.all-three first (λ _ → 0) v skipped skipped-first three-of (marks Ps)) (none-at-all v (three-items three-of (marks Ps))))) (+-zero _)))
    , carried (three-items three-of (marks (P ∷ Ps))) (three-items three-of (marks Ps)) rest (λ us → us) (λ f _ v → trans (all-rest f v (asked-by P) T) (Everywhere.all-three (λ us → f (rest us)) f v skipped (λ us → cong f (skipped-rest us)) three-of (marks Ps))) Ps (table-follows Ps)
    where T = tri-each skipped (marks Ps)

  filled-sum : (c : List Nat → Nat) → c [] ≡ 0 → (v : Three n → Nat) (is : List (Item n)) → amount c v (filled is) ≡ amount c v is
  filled-sum c z v []                     = refl
  filled-sum c z v (item w [] ∷ is)       = trans (filled-sum c z v is) (cong (λ u → u * v w + amount c v is) (sym z))
  filled-sum c z v (item w (u ∷ us) ∷ is) = cong (c (u ∷ us) * v w +_) (filled-sum c z v is)

  -- Whatever comes first, the list has all that the table has.
  collected-sum : (c : List Nat → Nat) → c [] ≡ 0 → (v : Three n → Nat) (ws : List (Three n)) (T : Tri (List Nat) n) → amount c v (collected ws T) ≡ table-sum c v T
  collected-sum c z v []       T = filled-sum c z v (three-items three-of T)
  collected-sum {n} c z v (w ∷ ws) T = by (sorted w) (in-order-now w) (look (sorted w) T) refl
    where
    by : (x : Three n) → Rising x → (us : List Nat) → look x T ≡ us → amount c v (next x us ws T) ≡ table-sum c v T
    by x                  r       []       e = collected-sum c z v ws T
    by x@(three-of a b d) (p , q) (u ∷ us) e = trans (cong (c (u ∷ us) * v x +_) (collected-sum c z v ws (clear x T)))
      (trans (cong (λ us → c us * v x + table-sum c v (clear x T)) (sym e)) (sym (Emptied.out-three c z v three-of a b d p q T)))

-- THE AGENDA has for each forest what it asks for, no more and no less.
agenda-follows : (Ps : List (Plan 0 n)) → Follows (λ us → us) (agenda Ps) Ps
agenda-follows Ps = carried (agenda Ps) (three-items three-of (marks Ps)) (λ us → us) (λ us → us) (λ f z v → collected-sum f z v (all-asked Ps) (marks Ps)) Ps (table-follows Ps)

-- The triples in the list are those that `on-triples` adds.
module _ (N : Numbers n) (v : Three n → Nat) (same : (a b c : Var n) → v (three-of a b c) ≡ three N a b c) where
  private
    edges-same : (F : Forest m) (ps : Family (Var n) m) (p : Var n) → sum-of v (edges-at F ps p) ≡ edges-with N F ps p
    edges-same {m = zero}  _       _        p = refl
    edges-same {m = suc m} (F , o) (ps , q) p = trans (sum-++ v (edges-at F ps p) (edge-at o ps q p)) (plus (edges-same F ps p) (by o))
      where
      by : (o : Maybe (Var m)) → sum-of v (edge-at o ps q p) ≡ edge-with N o ps q p
      by nothing  = refl
      by (just i) = trans (+-zero _) (same (at ps i) q p)

    triples-same : (F : Forest m) (ps : Family (Var n) m) → sum-of v (triples-in F ps) ≡ on-triples N F ps
    triples-same {m = zero}  _       _        = refl
    triples-same {m = suc m} (F , _) (ps , p) = trans (sum-++ v (triples-in F ps) (edges-at F ps p)) (plus (triples-same F ps) (edges-same F ps p))

  asked-sum : (P : Plan 0 n) → sum-of v (asked-by P) ≡ on-triples N (forest-of P) (in-order P (everyone n))
  asked-sum P = triples-same (forest-of P) (in-order P (everyone n))

------------------------------------------------------------------------
-- 4. A STEP RAISES the lower limit of each term, or leaves it. The upper ones stay.

Rises : List Row → List Row → Set
Rises []       []       = ⊤
Rises (r ∷ rs) (s ∷ ss) = ((bottom r ≤ bottom s) × (top r ≡ top s)) × Rises rs ss
Rises []       (_ ∷ _)  = ⊥
Rises (_ ∷ _)  []       = ⊥

private
  larger-is : (a b : Nat) (P : Nat → Set) → P a → P b → P (larger a b)
  larger-is a b P p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → P (choose c b a)
    by true  = q
    by false = p

  less-one : (a b : Nat) → suc b ≤ a → b ≤ a
  less-one (suc a) zero    l = tt
  less-one (suc a) (suc b) l = less-one a b l

  larger-both : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-both a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (c : Bool) → Means a b c → (a ≤ choose c b a) × (b ≤ choose c b a)
    by true  t = t , ≤-refl b
    by false t = ≤-refl a , less-one a b t

  less-more : (a b k : Nat) → a ≤ b → (a - k) ≤ (b - k)
  less-more a       b       zero    l = l
  less-more zero    b       (suc k) l = tt
  less-more (suc a) (suc b) (suc k) l = less-more a b k l
  less-more (suc a) zero    (suc k) ()

  raised : (o t s w s′ w′ u : Nat) → s ≤ s′ → w ≤ w′ → bottom (row o t s w u) ≤ bottom (row o t s′ w′ u)
  raised o t s w s′ w′ u p q = larger-is ((o + s) - t) ((o + w) - t) (_≤ larger ((o + s′) - t) ((o + w′) - t))
    (≤-trans ((o + s) - t) ((o + s′) - t) (larger ((o + s′) - t) ((o + w′) - t)) (less-more (o + s) (o + s′) t (≤-plus o o s s′ (≤-refl o) p)) (fst (larger-both ((o + s′) - t) ((o + w′) - t))))
    (≤-trans ((o + w) - t) ((o + w′) - t) (larger ((o + s′) - t) ((o + w′) - t)) (less-more (o + w) (o + w′) t (≤-plus o o w w′ (≤-refl o) q)) (snd (larger-both ((o + s′) - t) ((o + w′) - t))))

rises-refl : (rs : List Row) → Rises rs rs
rises-refl []       = tt
rises-refl (r ∷ rs) = (≤-refl (bottom r) , refl) , rises-refl rs

rises-trans : (rs ss ts : List Row) → Rises rs ss → Rises ss ts → Rises rs ts
rises-trans []       []       []       _              _              = tt
rises-trans (r ∷ rs) (s ∷ ss) (t ∷ ts) ((a , e) , hs) ((b , f) , ks) = (≤-trans (bottom r) (bottom s) (bottom t) a b , trans e f) , rises-trans rs ss ts hs ks
rises-trans []       []       (_ ∷ _)  _ ()
rises-trans []       (_ ∷ _)  _        () _
rises-trans (_ ∷ _)  []       _        () _
rises-trans (_ ∷ _)  (_ ∷ _)  []       _ ()

rises-added : (rs ss : List Row) → Rises rs ss → (lowest (now rs) ≤ lowest (now ss)) × (highest (now rs) ≡ highest (now ss))
rises-added []       []       _              = tt , refl
rises-added (r ∷ rs) (s ∷ ss) ((a , e) , hs) = ≤-plus (bottom r) (bottom s) (lowest (now rs)) (lowest (now ss)) a (fst (rises-added rs ss hs)) , plus e (snd (rises-added rs ss hs))
rises-added []       (_ ∷ _)  ()
rises-added (_ ∷ _)  []       ()

add-rises : (s : Nat) (us vs : List Nat) (rs : List Row) → Rises rs (add-to s us vs rs)
add-rises s us vs []                  = tt
add-rises s us vs (row o t p w u ∷ rs) = (raised o t p w _ _ u (≤-more p (s * first vs)) (≤-more w (first us * first vs)) , refl) , add-rises s (rest us) (rest vs) rs

------------------------------------------------------------------------
-- 5. BUDGETS

size : List (Item n) → Nat
size []       = 0
size (_ ∷ is) = suc (size is)

drop : Nat → List (Item n) → List (Item n)
drop zero    is       = is
drop (suc g) []       = []
drop (suc g) (_ ∷ is) = drop g is

module Budgets {n : Nat} (value : Three n → List Nat) where

  -- In two parts or at once: the same state
  SPLIT : (g h : Nat) (S : State n) → refine value (g + h) S ≡ refine value h (refine value g S)
  SPLIT zero    h S                     = refl
  SPLIT (suc g) h (state rs [] d)       = sym (nothing-left h)
    where
    nothing-left : (h : Nat) → refine value h (state rs [] d) ≡ state rs [] d
    nothing-left zero    = refl
    nothing-left (suc h) = refl
  SPLIT (suc g) h (state rs (i ∷ is) d) = SPLIT g h (state (worked value i rs) is (suc d))

  MONOTONE : (g : Nat) (S : State n) → Rises (rows S) (rows (refine value g S))
  MONOTONE zero    S                     = rises-refl (rows S)
  MONOTONE (suc g) (state rs [] d)       = rises-refl rs
  MONOTONE (suc g) (state rs (i ∷ is) d) = rises-trans rs _ _ (add-rises (first (uses i)) (rest (uses i)) (value (who i)) rs) (MONOTONE g (state (worked value i rs) is (suc d)))

  -- What is left, and what was paid: one unit for each item that is gone, and no more
  what-is-left : (g : Nat) (S : State n) → ahead (refine value g S) ≡ drop g (ahead S)
  what-is-left zero    S                     = refl
  what-is-left (suc g) (state rs [] d)       = refl
  what-is-left (suc g) (state rs (i ∷ is) d) = what-is-left g (state (worked value i rs) is (suc d))

  CHARGE : (g : Nat) (S : State n) → spent (refine value g S) + size (ahead (refine value g S)) ≡ spent S + size (ahead S)
  CHARGE zero    S                     = refl
  CHARGE (suc g) (state rs [] d)       = refl
  CHARGE (suc g) (state rs (i ∷ is) d) = trans (CHARGE g (state (worked value i rs) is (suc d))) (later d (size is))
    where
    later : (a b : Nat) → suc a + b ≡ a + suc b
    later zero    b = refl
    later (suc a) b = cong suc (later a b)

  within-budget : (g : Nat) (S : State n) → spent (refine value g S) ≤ spent S + g
  within-budget zero    S                     = ≤-more (spent S) 0
  within-budget (suc g) (state rs [] d)       = ≤-more d (suc g)
  within-budget (suc g) (state rs (i ∷ is) d) = subst (spent (refine value g (state (worked value i rs) is (suc d))) ≤_) (later d g) (within-budget g (state (worked value i rs) is (suc d)))
    where
    later : (a b : Nat) → suc a + b ≡ a + suc b
    later zero    b = refl
    later (suc a) b = cong suc (later a b)

  ----------------------------------------------------------------------
  -- Rows after some items, with the sums at once

  closed : (List Nat → List Nat) → (List Nat → List Nat) → List (Item n) → List Row → List Row
  closed c from is []       = []
  closed c from is (r ∷ rs) = row (ones r) (twos r) (by-shared r + amount first (λ w → first (from (value w))) is) (by-own r + amount (λ us → first (c us)) (λ w → first (from (value w))) is) (top r)
                            ∷ closed (λ us → rest (c us)) (λ ks → rest (from ks)) is rs

  private
    row-is : {r : Row} {s s′ w w′ : Nat} → s ≡ s′ → w ≡ w′ → row (ones r) (twos r) s w (top r) ≡ row (ones r) (twos r) s′ w′ (top r)
    row-is refl refl = refl

    more : {x y : Row} {xs ys : List Row} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    more refl refl = refl

    closed-none : (c from : List Nat → List Nat) (rs : List Row) → rs ≡ closed c from [] rs
    closed-none c from []       = refl
    closed-none c from (r ∷ rs) = more (row-is {r = r} (sym (+-zero (by-shared r))) (sym (+-zero (by-own r)))) (closed-none _ _ rs)

    closed-more : (c from : List Nat → List Nat) (i : Item n) (is : List (Item n)) (rs : List Row) → closed c from is (add-to (first (uses i)) (c (uses i)) (from (value (who i))) rs) ≡ closed c from (i ∷ is) rs
    closed-more c from i is []       = refl
    closed-more c from i is (r ∷ rs) = more (row-is {r = r} (+-assoc (by-shared r) _ _) (+-assoc (by-own r) _ _)) (closed-more (λ us → rest (c us)) (λ ks → rest (from ks)) i is rs)

  -- The first g items
  some : Nat → List (Item n) → List (Item n)
  some zero    is       = []
  some (suc g) []       = []
  some (suc g) (i ∷ is) = i ∷ some g is

  refined-rows : (g : Nat) (S : State n) → rows (refine value g S) ≡ closed rest (λ ks → ks) (some g (ahead S)) (rows S)
  refined-rows zero    S                     = closed-none _ _ (rows S)
  refined-rows (suc g) (state rs [] d)       = closed-none _ _ rs
  refined-rows (suc g) (state rs (i ∷ is) d) = trans (refined-rows g (state (worked value i rs) is (suc d))) (closed-more rest (λ ks → ks) i (some g is) rs)

  some-all : (is : List (Item n)) → some (size is) is ≡ is
  some-all []       = refl
  some-all (i ∷ is) = cong (i ∷_) (some-all is)

  -- Up to there, the first forest has all it asked for.
  first-done : (v : Three n → Nat) (is : List (Item n)) → amount first v (some (until-first is) is) ≡ amount first v is
  first-done v []       = refl
  first-done v (i ∷ is) = by (until-first is) refl (first (uses i)) refl
    where
    by : (k : Nat) → until-first is ≡ k → (s : Nat) → first (uses i) ≡ s → amount first v (some (one-longer k s) (i ∷ is)) ≡ first (uses i) * v (who i) + amount first v is
    by zero    e zero    f = trans (trans (cong (λ k → amount first v (some k is)) (sym e)) (first-done v is)) (cong (λ s → s * v (who i) + amount first v is) (sym f))
    by zero    e (suc s) f = cong (first (uses i) * v (who i) +_) (trans (cong (λ k → amount first v (some k is)) (sym e)) (first-done v is))
    by (suc k) e s       f = cong (first (uses i) * v (who i) +_) (trans (cong (λ k → amount first v (some k is)) (sym e)) (first-done v is))

------------------------------------------------------------------------
-- 6. THE END, for a table and the masses of triples in it

module Ending {n : Nat} (t : Table (List Nat) n) (value : Three n → List Nat)
              (right : (a b c : Var n) → value (three-of a b c) ≡ triple-at (singles t) (pairs t) (triples t) a b c)
              (front : (a b c : Var n) → value (three-of a b c) ≡ value (three-of b a c)) (back : (a b c : Var n) → value (three-of a b c) ≡ value (three-of a c b)) where
  open Budgets value

  private
    from-table : (from : List Nat → List Nat) → Numbers n
    from-table from = read (λ ks → first (from ks)) t

    mass : (List Nat → List Nat) → Three n → Nat
    mass from w = first (from (value w))

    mass-alike : (from : List Nat → List Nat) → Alike (mass from)
    mass-alike from = alike (λ a b c → cong (λ ks → first (from ks)) (front a b c)) (λ a b c → cong (λ ks → first (from ks)) (back a b c))

    sums : (from : List Nat → List Nat) (P : Plan 0 n) → sum-of (mass from) (asked-by P) ≡ on-triples (from-table from) (forest-of P) (in-order P (everyone n))
    sums from P = asked-sum (from-table from) (mass from) (λ a b c → cong (λ ks → first (from ks)) (right a b c)) P

    limits-are : {a b c d : Nat} {p q : Limits} → a ≡ c → b ≡ d → p ≡ q → (from-to a b) and p ≡ (from-to c d) and q
    limits-are refl refl refl = refl

  module _ (S : Plan 0 n) where

    private
      finished : (k : Nat) (c from : List Nat → List Nat) (is : List (Item n)) → ((from : List Nat → List Nat) → amount first (mass from) is ≡ sum-of (mass from) (asked-by S)) → Follows c is (own-plans k from t)
               → now (closed c from is (first-rows (own-plans k from t) from t)) ≡ from-to (lowest (for-each k (λ N → better (along S N) (own N)) from t)) (highest (for-each k own from t))
      finished zero    c from is h f = refl
      finished (suc k) c from is h f = limits-are
          (cong (λ x → larger ((all-singles N (everyone n) + fst x) - each-pair N (everyone n)) ((all-singles N (everyone n) + snd x) - each-pair N (everyone n))) (pair-is shared-sum own-sum)) refl
          (finished k (λ us → rest (c us)) (λ ks → rest (from ks)) is h (snd f))
        where
        N  = from-table from
        P  = plan (grown-for N)
        shared-sum = trans (h from) (sums from S)
        own-sum = trans (fst f (mass from) (mass-alike from)) (sums from P)

      -- The upper limits are there before any triple.
      tops : (k : Nat) (from : List Nat → List Nat) → highest (now (first-rows (own-plans k from t) from t)) ≡ highest (for-each k own from t)
      tops zero    from = refl
      tops (suc k) from = plus refl (tops k (λ ks → rest (from ks)))

      -- As soon as the shared forest has its triples
      shared-reached : (k : Nat) (c from : List Nat → List Nat) (is : List (Item n)) → ((from : List Nat → List Nat) → amount first (mass from) is ≡ sum-of (mass from) (asked-by S))
                     → lowest (for-each k (along S) from t) ≤ lowest (now (closed c from is (first-rows (own-plans k from t) from t)))
      shared-reached zero    c from is h = tt
      shared-reached (suc k) c from is h = ≤-plus (lower N S) (larger x y) (lowest (for-each k (along S) (λ ks → rest (from ks)) t)) _
          (subst (_≤ larger x y) (cong (λ s → (all-singles N (everyone n) + s) - each-pair N (everyone n)) (trans (h from) (sums from S))) (fst (larger-both x y)))
          (shared-reached k (λ us → rest (c us)) (λ ks → rest (from ks)) is h)
        where
        N = from-table from
        P = plan (grown-for N)
        x = (all-singles N (everyone n) + amount first (mass from) is) - each-pair N (everyone n)
        y = (all-singles N (everyone n) + amount (λ us → first (c us)) (mass from) is) - each-pair N (everyone n)

    from-plans : (k : Nat) → State n
    from-plans k = state (first-rows (own-plans k (λ ks → ks) t) (λ ks → ks) t) (agenda (S ∷ own-plans k (λ ks → ks) t)) 0

    -- The whole agenda: the better lower limit of the two forests for each term, as if all triples were solved at once
    all-done : (k : Nat) → now (rows (refine value (size (ahead (from-plans k))) (from-plans k))) ≡ from-to (lowest (for-each k (λ N → better (along S N) (own N)) (λ ks → ks) t)) (highest (for-each k own (λ ks → ks) t))
    all-done k = trans (cong now (trans (refined-rows (size (ahead (from-plans k))) (from-plans k)) (cong (λ is → closed rest (λ ks → ks) is (rows (from-plans k))) (some-all (ahead (from-plans k))))))
      (finished k rest (λ ks → ks) (ahead (from-plans k)) (λ from → fst follow (mass from) (mass-alike from)) (snd follow))
      where follow = agenda-follows (S ∷ own-plans k (λ ks → ks) t)

    top-stays : (k g : Nat) → highest (now (rows (refine value g (from-plans k)))) ≡ highest (for-each k own (λ ks → ks) t)
    top-stays k g = trans (sym (snd (rises-added _ _ (MONOTONE g (from-plans k))))) (tops k (λ ks → ks))

    shared-there : (k : Nat) → lowest (for-each k (along S) (λ ks → ks) t) ≤ lowest (now (rows (refine value (until-first (ahead (from-plans k))) (from-plans k))))
    shared-there k = subst (λ rs → lowest (for-each k (along S) (λ ks → ks) t) ≤ lowest (now rs)) (sym (refined-rows (until-first is) (from-plans k)))
      (shared-reached k rest (λ ks → ks) (some (until-first is) is) (λ from → trans (first-done (mass from) is) (fst (agenda-follows (S ∷ own-plans k (λ ks → ks) t)) (mass from) (mass-alike from))))
      where is = ahead (from-plans k)

------------------------------------------------------------------------
-- 7. FOR BLOCKS

module _ {j n : Nat} (Ps : Terms j) (as : Family (Block j) n) where
  private
    value = mass-of Ps as

    turned : (a b c d e g : Block j) → ({v : Val j} → Shows a v → Shows b v → Shows c v → (Shows d v × Shows e v) × Shows g v)
           → ({v : Val j} → Shows d v → Shows e v → Shows g v → (Shows a v × Shows b v) × Shows c v) → masses Ps (joint (joint a b) c) ≡ masses Ps (joint (joint d e) g)
    turned a b c d e g there back = masses-alike Ps _ _ λ v → turn a b c d e g there , turn d e g a b c back
      where
      turn : (a b c d e g : Block j) → ({v : Val j} → Shows a v → Shows b v → Shows c v → (Shows d v × Shows e v) × Shows g v) → {v : Val j} → Shows (joint (joint a b) c) v → Shows (joint (joint d e) g) v
      turn a b c d e g h s = let ab , z = fst (joint-exact (joint a b) c _) s ; x , y = fst (joint-exact a b _) ab ; pq , r = h x y z in snd (joint-exact (joint d e) g _) (snd (joint-exact d e _) pq , r)

    front : (a b c : Var n) → value (three-of a b c) ≡ value (three-of b a c)
    front a b c = turned (at as a) (at as b) (at as c) (at as b) (at as a) (at as c) (λ x y z → (y , x) , z) (λ x y z → (y , x) , z)

    back : (a b c : Var n) → value (three-of a b c) ≡ value (three-of a c b)
    back a b c = turned (at as a) (at as b) (at as c) (at as a) (at as c) (at as b) (λ x y z → (x , z) , y) (λ x y z → (x , z) , y)

  open Budgets value public
  private module E = Ending (known Ps as) value (λ a b c → sym (triple-right (masses Ps) (masses-alike Ps) as a b c)) front back

  -- After so many triples
  after : Nat → State n
  after g = refine value g (begun Ps as)

  -- The whole agenda gives CA34G's better lower limits, and at each point the upper limit is that of the separate forests.
  ALL-DONE : now (rows (after (size (ahead (begun Ps as))))) ≡ from-to (lowest (limits-by both Ps as)) (highest (limits-by separate Ps as))
  ALL-DONE = E.all-done (shared-plan (known Ps as)) (length Ps)

  TOP : (g : Nat) → highest (now (rows (after g))) ≡ highest (limits-by separate Ps as)
  TOP = E.top-stays (shared-plan (known Ps as)) (length Ps)

  -- `opened` has at least the lower limit of the shared forest.
  OPENED : lowest (limits-by shared Ps as) ≤ lowest (now (rows (opened Ps as)))
  OPENED = E.shared-there (shared-plan (known Ps as)) (length Ps)

  -- With CA30E's test for each term, no single forest has a lower upper limit.
  CERTIFIED : all-tested (length Ps) (λ ks → ks) (known Ps as) ≡ true → (g : Nat) (Q : Plan 0 n) → highest (now (rows (after g))) ≤ sum-upper Ps (forest-of Q) (in-order Q as)
  CERTIFIED yes g Q = subst (_≤ sum-upper Ps (forest-of Q) (in-order Q as)) (sym (TOP g)) (never-above as Ps yes Q)

  -- No budget gets above the lower limit that all triples give.
  never-more : (g : Nat) → lowest (now (rows (after g))) ≤ lowest (limits-by both Ps as)
  never-more g = subst (lowest (now (rows (after g))) ≤_) (cong lowest ALL-DONE)
    (subst (λ S → lowest (now (rows (after g))) ≤ lowest (now (rows S))) (trans (sym (SPLIT g whole (begun Ps as))) (trans (cong (λ k → after k) (+-comm g whole)) (trans (SPLIT whole g (begun Ps as)) (done-stays g))))
      (fst (rises-added _ _ (MONOTONE whole (after g)))))
    where
    whole = size (ahead (begun Ps as))
    empty : (is : List (Item n)) → drop (size is) is ≡ []
    empty []       = refl
    empty (_ ∷ is) = empty is
    stays : (g : Nat) (S : State n) → ahead S ≡ [] → refine value g S ≡ S
    stays zero    S               e    = refl
    stays (suc g) (state rs .[] d) refl = refl
    done-stays : (g : Nat) → refine value g (after whole) ≡ after whole
    done-stays g = stays g (after whole) (trans (what-is-left whole (begun Ps as)) (empty (ahead (begun Ps as))))

  -- THE MASS OF THE UNION is within the limits, whatever was spent.
  ENCLOSES : (g : Nat) (us : List (Val j)) → Lists (Tuples.Some (weighs j Ps) as) us → (lowest (now (rows (after g))) ≤ total (weighs j Ps) us) × (total (weighs j Ps) us ≤ highest (now (rows (after g))))
  ENCLOSES g us U = ≤-trans (lowest (now (rows (after g)))) (lowest (limits-by both Ps as)) (total (weighs j Ps) us) (never-more g) (fst (fst (snd (snd (all-enclose as))) Ps us U))
                  , subst (total (weighs j Ps) us ≤_) (sym (TOP g)) (snd (fst (snd (all-enclose as)) Ps us U))
