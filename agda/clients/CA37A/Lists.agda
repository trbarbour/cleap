{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: functions on 0 .. n as lists, and the tests of CA35B on them. Each list is made once. So a
-- number that `propose` and `tested` ask for again and again is computed once.
module CA37A.Lists where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA35B.Depths
open import CA35B.Language using (≤-self; ≤-up; less; back)
open import CA37A.Hidden using (same?)

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. The values at 0 .. n, those below n, and those from n down

upto : (n : Nat) → (Nat → A) → List A
upto zero    f = f 0 ∷ []
upto (suc n) f = f 0 ∷ upto n (later f)

first : (n : Nat) → (Nat → A) → List A
first zero    f = []
first (suc n) f = f 0 ∷ first n (later f)

down-from : (n : Nat) → (Nat → A) → List A
down-from zero    f = f 0 ∷ []
down-from (suc n) f = f (suc n) ∷ down-from n f

map : (A → B) → List A → List B
map g []       = []
map g (x ∷ xs) = g x ∷ map g xs

turn : List A → List A → List A
turn []       acc = acc
turn (x ∷ xs) acc = turn xs (x ∷ acc)

upto≡ : {f g : Nat → A} (n : Nat) → ((i : Nat) → i ≤ n → f i ≡ g i) → upto n f ≡ upto n g
upto≡ zero    h = cong (_∷ []) (h 0 tt)
upto≡ {f = f} {g} (suc n) h = trans (cong (_∷ upto n (later f)) (h 0 tt)) (cong (g 0 ∷_) (upto≡ n λ i → h (suc i)))

map-upto : (g : A → B) (f : Nat → A) (n : Nat) → map g (upto n f) ≡ upto n (λ i → g (f i))
map-upto g f zero    = refl
map-upto g f (suc n) = cong (g (f 0) ∷_) (map-upto g (later f) n)

down-is : (n : Nat) (f : Nat → A) → down-from n f ≡ upto n (λ k → f (n - k))
down-is zero    f = refl
down-is (suc n) f = cong (f (suc n) ∷_) (down-is n f)

private
  down-end : (n : Nat) (f : Nat → A) → down-from (suc n) f ≡ (down-from n (later f) ++ (f 0 ∷ []))
  down-end zero    f = refl
  down-end (suc n) f = cong (f (suc (suc n)) ∷_) (down-end n f)

  append : (xs : List A) (x : A) (ys : List A) → ((xs ++ (x ∷ [])) ++ ys) ≡ (xs ++ (x ∷ ys))
  append []       x ys = refl
  append (z ∷ xs) x ys = cong (z ∷_) (append xs x ys)

  no-more : (xs : List A) → (xs ++ []) ≡ xs
  no-more []       = refl
  no-more (x ∷ xs) = cong (x ∷_) (no-more xs)

  turned-onto : (n : Nat) (f : Nat → A) (acc : List A) → turn (upto n f) acc ≡ (down-from n f ++ acc)
  turned-onto zero    f acc = refl
  turned-onto (suc n) f acc = trans (turned-onto n (later f) (f 0 ∷ acc)) (trans (sym (append (down-from n (later f)) (f 0) acc)) (cong (_++ acc) (sym (down-end n f))))

turned : (n : Nat) (f : Nat → A) → turn (upto n f) [] ≡ upto n (λ k → f (n - k))
turned n f = trans (turned-onto n f []) (trans (no-more _) (down-is n f))

------------------------------------------------------------------------
-- 2. Tests

all-of : (A → Bool) → List A → Bool
all-of p []       = true
all-of p (x ∷ []) = p x
all-of p (x ∷ xs@(_ ∷ _)) = p x && all-of p xs

all-upto : (p : A → Bool) (f : Nat → A) (n : Nat) → all-of p (upto n f) ≡ every n (λ i → p (f i))
all-upto p f zero          = refl
all-upto p f (suc zero)    = refl
all-upto p f (suc (suc n)) = cong (p (f 0) &&_) (all-upto p (later f) (suc n))

none : List Bool → Bool
none = all-of not

none-upto : (f : Nat → Bool) (n : Nat) → none (upto n f) ≡ every n (λ i → not (f i))
none-upto = all-upto not

-- Two answers are equal if each "yes" is one of the other.
both-ways : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
both-ways true  b     h g = sym (h refl)
both-ways false true  h g = g refl
both-ways false false h g = refl

every≡ : (n : Nat) {p q : Nat → Bool} → ((i : Nat) → i ≤ n → p i ≡ q i) → every n p ≡ every n q
every≡ n {p} {q} h = both-ways _ _ (λ e → is-every n q λ i i≤ → trans (sym (h i i≤)) (every-is n p e i i≤)) (λ e → is-every n p λ i i≤ → trans (h i i≤) (every-is n q e i i≤))

every-turned : (n : Nat) (p : Nat → Bool) → every n p ≡ every n (λ k → p (n - k))
every-turned n p = both-ways _ _ (λ e → is-every n _ λ k k≤ → every-is n p e (n - k) (less n k))
  (λ e → is-every n p λ i i≤ → trans (cong p (sym (back n i i≤))) (every-is n _ e (n - i) (less n i)))

-- A condition on the last number only
at-last : (n : Nat) (p : Nat → Bool) → every n (λ i → (i == n) implies p i) ≡ p n
at-last n p = both-ways _ _ (λ e → is-implied _ _ (every-is n _ e n (≤-self n)) (same n))
  (λ e → is-every n _ λ i i≤ → implied (i == n) (p i) λ s → trans (cong p (equal i n s)) e)
  where
  same : (n : Nat) → (n == n) ≡ true
  same zero    = refl
  same (suc n) = same n
  equal : (m n : Nat) → (m == n) ≡ true → m ≡ n
  equal zero    zero    e = refl
  equal (suc m) (suc n) e = cong suc (equal m n e)

------------------------------------------------------------------------
-- 3. `propose` on lists: a family of draws, and one draw

-- Does the draw matter? And which of its depths are wanted?
Line : Set
Line = Bool × List Bool

yes-at no-at : Line → Bool
yes-at (r , [])     = true
yes-at (r , c ∷ cs) = r implies (c && none cs)
no-at (r , [])      = true
no-at (r , c ∷ _)   = r implies not c

behind : Line → Line
behind (r , [])     = r , []
behind (r , _ ∷ cs) = r , cs

proposal : Nat → List Line → List (Maybe Bool)
proposal zero    _        = []
proposal (suc m) []       = []
proposal (suc m) (_ ∷ ls) = choose (all-of yes-at ls) (all-of no-at ls) ∷ proposal m (map behind ls)

private
  cons≡ : {a b : A} {xs ys : List A} → a ≡ b → xs ≡ ys → (a ∷ xs) ≡ (b ∷ ys)
  cons≡ refl refl = refl

  choose≡ : {a b c d : Bool} → a ≡ b → c ≡ d → choose a c ≡ choose b d
  choose≡ refl refl = refl

  implies≡ : (r : Bool) {a b : Bool} → a ≡ b → (r implies a) ≡ (r implies b)
  implies≡ r e = cong (r implies_) e

proposal-is : (m : Nat) (R : Nat → Bool) (Q : Nat → Nat → Bool) → proposal m (upto m (λ x → R x , upto x (Q x))) ≡ first m (propose m R Q)
proposal-is zero    R Q = refl
proposal-is (suc m) R Q = cons≡
  (choose≡ (trans (all-upto yes-at _ m) (every≡ m λ x _ → implies≡ (R (suc x)) (cong (Q (suc x) 0 &&_) (none-upto (later (Q (suc x))) x)))) (all-upto no-at _ m))
  (trans (cong (proposal m) (map-upto behind _ m)) (proposal-is m (later R) λ x k → Q (suc x) (suc k)))

one-proposal : Nat → List Bool → List (Maybe Bool)
one-proposal zero    _        = []
one-proposal (suc m) []       = []
one-proposal (suc m) (p ∷ ps) = choose (p && none ps) (not p) ∷ one-proposal m ps

one-is : (m : Nat) (P : Nat → Bool) → one-proposal m (upto m P) ≡ first m (propose m (_== m) (λ _ → P))
one-is zero    P = refl
one-is (suc m) P = cons≡ (choose≡ (trans (cong (P 0 &&_) (none-upto (later P) m)) (sym (at-last m λ x → P 0 && every x λ k → not (P (suc k))))) (sym (at-last m λ _ → not (P 0))))
  (one-is m (later P))

------------------------------------------------------------------------
-- 4. What answers keep, on lists

no-more-of : List A → List Bool
no-more-of []       = false ∷ []
no-more-of (_ ∷ xs) = false ∷ no-more-of xs

if-so : Bool → List Bool → List Bool → List Bool
if-so true  xs ys = xs
if-so false xs ys = ys

kept : List (Maybe Bool) → List Bool
kept []       = true ∷ []
kept (a ∷ as) = not-no a ∷ if-so (not-yes a) (kept as) (no-more-of as)

kept-is : (n : Nat) (f : Nat → Maybe Bool) → kept (first n f) ≡ upto n (keeps f n)
kept-is zero    f = refl
kept-is (suc n) f = cong (not-no (f 0) ∷_) (by (not-yes (f 0)))
  where
  nothing-left : (n : Nat) (f : Nat → A) → no-more-of (first n f) ≡ upto n (λ _ → false)
  nothing-left zero    f = refl
  nothing-left (suc n) f = cong (false ∷_) (nothing-left n (later f))
  by : (b : Bool) → if-so b (kept (first n (later f))) (no-more-of (first n (later f))) ≡ upto n (λ k → b && keeps (later f) n k)
  by true  = kept-is n (later f)
  by false = nothing-left n (later f)

if-then : Bool → Bool → Bool → Bool
if-then true  a b = a
if-then false a b = b

-- Do the answers keep just what is wanted?
agrees : List (Maybe Bool) → List Bool → Bool
agrees _        []               = true
agrees _        (c ∷ [])         = same? true c
agrees []       (_ ∷ _ ∷ _)      = false
agrees (a ∷ as) (c ∷ cs@(_ ∷ _)) = same? (not-no a) c && if-then (not-yes a) (agrees as cs) (none cs)

private
  same-false : (b : Bool) → same? false b ≡ not b
  same-false b = refl

agrees-is : (m x : Nat) (f : Nat → Maybe Bool) (q : Nat → Bool) → x ≤ m → agrees (first m f) (upto x q) ≡ every x (λ k → same? (keeps f x k) (q k))
agrees-is zero    zero    f q x≤ = refl
agrees-is (suc m) zero    f q x≤ = refl
agrees-is (suc m) (suc x) f q x≤ = trans (shape x) (cong (same? (not-no (f 0)) (q 0) &&_) (by (not-yes (f 0))))
  where
  shape : (x : Nat) → agrees (first (suc m) f) (upto (suc x) q) ≡ (same? (not-no (f 0)) (q 0) && if-then (not-yes (f 0)) (agrees (first m (later f)) (upto x (later q))) (none (upto x (later q))))
  shape zero    = refl
  shape (suc x) = refl
  by : (b : Bool) → if-then b (agrees (first m (later f)) (upto x (later q))) (none (upto x (later q))) ≡ every x (λ k → same? (b && keeps (later f) x k) (q (suc k)))
  by true  = agrees-is m x (later f) (later q) x≤
  by false = none-upto (later q) x
