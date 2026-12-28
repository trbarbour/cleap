{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D, the theorems for any members that each show finitely many things, and then for
-- CA27F's blocks.
--
-- * The new upper limit is never below the number of the union, for every ledger that is right
--   and whose solved triples aren't too low. Every question of CA30R's keeps a ledger so.
-- * With the same ledger and plan it is never above CA30R's.
-- * It is the number itself when the pairs and triples of the plan are solved, and for each
--   member two earlier ones hold all that it shares with any. For three members they always do.
module CA31D.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; reflexive ; +-mono ; +-comm ; +-assoc ; +-zero ; +-suc ; ≤-cancel ; _≤ᵇ_ ; choose ; smaller ; smaller-fits ; smaller-greatest ; difference-least ; difference-covers)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing ; united ; either-and-both ; as-long)
open import CA29D.Exact using (listing-as ; empty-size) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone ; same)
open import CA30E.OfBlocks using () renaming (module Limits to Sides)
open import CA30E.Orders using (at-each ; at-everyone ; at-in-order ; name ; name-position ; singles-in-order)
open import CA30E.Plan using (Plan ; _⊹_ ; forest-of ; in-order ; position ; parts)
open import CA30R.Ledger
open import CA30R.Right using (change-cell-keeps ; module Enclosed)
open import CA30R.Spend
open import CA31D.Two

private variable
  m n : Nat
  Y : Set

------------------------------------------------------------------------
-- 1. Numbers

private
  if-true : {a b : Nat} → (a ≤ᵇ b) ≡ true → a ≤ b
  if-true {zero}  {b}     e = tt
  if-true {suc a} {zero}  ()
  if-true {suc a} {suc b} e = if-true {a} {b} e

  if-false : {a b : Nat} → (a ≤ᵇ b) ≡ false → b ≤ a
  if-false {zero}  {b}     ()
  if-false {suc a} {zero}  e = tt
  if-false {suc a} {suc b} e = if-false {a} {b} e

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b with a ≤ᵇ b in e
  ... | true  = if-true {a} {b} e
  ... | false = ≤-refl a

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b with a ≤ᵇ b in e
  ... | true  = ≤-refl b
  ... | false = if-false {a} {b} e

  less : (a b : Nat) → (a - b) ≤ a
  less a b = difference-least a b a (subst (a ≤_) (+-comm a b) (subst (_≤ a + b) (+-zero a) (+-mono a a 0 b (≤-refl a) tt)))

  -- What is taken off may only grow.
  take-more : (a b c : Nat) → b ≤ c → (a - c) ≤ (a - b)
  take-more a b c l = difference-least a c (a - b) (≤-trans a (b + (a - b)) (c + (a - b)) (difference-covers a b (a - b) (≤-refl (a - b))) (+-mono b c (a - b) (a - b) l (≤-refl (a - b))))

  room : (a b c : Nat) → a + b ≤ c → a ≤ (c - b)
  room a zero    c       l = subst (_≤ c) (+-zero a) l
  room a (suc b) zero    l = ⊥-elim (subst (_≤ 0) (+-suc a b) l)
  room a (suc b) (suc c) l = room a b c (subst (_≤ suc c) (+-suc a b) l)

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  same-names : (a b : Var n) → same a b ≡ true → a ≡ b
  same-names {suc n} (inl _) (inl _) e = refl
  same-names {suc n} (inl _) (inr _) ()
  same-names {suc n} (inr _) (inl _) ()
  same-names {suc n} (inr a) (inr b) e = cong inr (same-names a b e)

  same-self : (a : Var n) → same a a ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr a) = same-self a

------------------------------------------------------------------------
-- 2. One changed cell

private
  change-at : (f : Y → Y) (xs : Family Y n) (i j : Var n) → (at (change f xs i) j ≡ at xs j) ⊎ ((j ≡ i) × (at (change f xs i) j ≡ f (at xs j)))
  change-at {n = suc n} f (xs , x) (inl _) (inl _) = inr (refl , refl)
  change-at {n = suc n} f (xs , x) (inl _) (inr j) = inl refl
  change-at {n = suc n} f (xs , x) (inr i) (inl _) = inl refl
  change-at {n = suc n} f (xs , x) (inr i) (inr j) = by (change-at f xs i j)
    where
    by : (at (change f xs i) j ≡ at xs j) ⊎ ((j ≡ i) × (at (change f xs i) j ≡ f (at xs j))) → _
    by (inl e)       = inl e
    by (inr (e , q)) = inr (cong inr e , q)

  changed-at : (f : Y → Y) (xs : Family Y n) (i : Var n) → at (change f xs i) i ≡ f (at xs i)
  changed-at {n = suc n} f (xs , x) (inl _) = refl
  changed-at {n = suc n} f (xs , x) (inr i) = changed-at f xs i

  look-at : (f : Cell n → Cell n) (t : Ledger n) (a b i j : Var n) →
            (look (change-cell f t a b) i j ≡ look t i j) ⊎ (((i ≡ a) × (j ≡ b)) × (look (change-cell f t a b) i j ≡ f (look t i j)))
  look-at f t a b i j = by (change-at (λ row → change f row b) t a i)
    where
    T = change-cell f t a b
    by : (at T i ≡ at t i) ⊎ ((i ≡ a) × (at T i ≡ change f (at t i) b)) → _
    by (inl e)       = inl (cong (λ row → at row j) e)
    by (inr (p , e)) = then (change-at f (at t i) b j)
      where
      e′ = cong (λ row → at row j) e
      then : _ → _
      then (inl q)       = inl (trans e′ q)
      then (inr (r , q)) = inr ((p , r) , trans e′ q)

  looked-at : (f : Cell n → Cell n) (t : Ledger n) (a b : Var n) → look (change-cell f t a b) a b ≡ f (look t a b)
  looked-at f t a b = trans (cong (λ row → at row b) (changed-at (λ row → change f row b) t a)) (changed-at f (at t a) b)

------------------------------------------------------------------------
-- 3. The best choice, as a number: it is one of the choices, and none is better.

private
  gives : Ledger n → Near n → Near n → Nat
  gives t a b = (low (snd a) + low (snd b)) - possible t a b

  with-two-least : (t : Ledger n) (a b : Near n) (best z : Nat) → best ≤ z → gives t a b ≤ z → with-two t a b best ≤ z
  with-two-least t a b best z p q with (low (snd a) + low (snd b)) ≤ᵇ best
  ... | true  = p
  ... | false = larger-least best (gives t a b) z p q

  with-two-up : (t : Ledger n) (a b : Near n) (best : Nat) → best ≤ with-two t a b best
  with-two-up t a b best with (low (snd a) + low (snd b)) ≤ᵇ best
  ... | true  = ≤-refl best
  ... | false = larger-first best (gives t a b)

  with-two-has : (t : Ledger n) (a b : Near n) (best : Nat) → gives t a b ≤ with-two t a b best
  with-two-has t a b best with (low (snd a) + low (snd b)) ≤ᵇ best in e
  ... | true  = ≤-trans (gives t a b) (low (snd a) + low (snd b)) best (less (low (snd a) + low (snd b)) (possible t a b)) (if-true {low (snd a) + low (snd b)} {best} e)
  ... | false = larger-second best (gives t a b)

  seconds-up : (t : Ledger n) (a : Near n) (bs : List (Near n)) (best : Nat) → best ≤ seconds t a bs best
  seconds-up t a []       best = ≤-refl best
  seconds-up t a (b ∷ bs) best = ≤-trans best (with-two t a b best) (seconds t a (b ∷ bs) best) (with-two-up t a b best) (seconds-up t a bs (with-two t a b best))

  seconds-has : (t : Ledger n) (a b : Near n) (bs : List (Near n)) (best : Nat) → b ∈ bs → gives t a b ≤ seconds t a bs best
  seconds-has t a b (c ∷ bs) best (inl e) = subst (λ c → gives t a b ≤ seconds t a (c ∷ bs) best) (sym e)
    (≤-trans (gives t a b) (with-two t a b best) (seconds t a (b ∷ bs) best) (with-two-has t a b best) (seconds-up t a bs (with-two t a b best)))
  seconds-has t a b (c ∷ bs) best (inr i) = seconds-has t a b bs (with-two t a c best) i

  firsts-up : (t : Ledger n) (as : List (Near n)) (best : Nat) → best ≤ firsts t as best
  firsts-up t []       best = ≤-refl best
  firsts-up t (a ∷ as) best = ≤-trans best (seconds t a as best) (firsts t (a ∷ as) best) (seconds-up t a as best) (firsts-up t as (seconds t a as best))

  -- Both are in the list, and `a` comes first.
  Ordered : Near n → Near n → List (Near n) → Set
  Ordered a b []       = ⊥
  Ordered a b (c ∷ as) = ((a ≡ c) × (b ∈ as)) ⊎ Ordered a b as

  firsts-has : (t : Ledger n) (a b : Near n) (as : List (Near n)) (best : Nat) → Ordered a b as → gives t a b ≤ firsts t as best
  firsts-has t a b (c ∷ as) best (inl (e , i)) = subst (λ c → gives t a b ≤ firsts t (c ∷ as) best) e
    (≤-trans (gives t a b) (seconds t a as best) (firsts t (a ∷ as) best) (seconds-has t a b as best i) (firsts-up t as (seconds t a as best)))
  firsts-has t a b (c ∷ as) best (inr o)       = firsts-has t a b as (seconds t c as best) o

  largest-low-has : (a : Near n) (as : List (Near n)) → a ∈ as → low (snd a) ≤ largest-low as
  largest-low-has a (c ∷ as) (inl e) = subst (λ c → low (snd a) ≤ larger (low (snd c)) (largest-low as)) (sym e) (larger-first (low (snd a)) (largest-low as))
  largest-low-has a (c ∷ as) (inr i) = ≤-trans (low (snd a)) (largest-low as) (largest-low (c ∷ as)) (largest-low-has a as i) (larger-second (low (snd c)) (largest-low as))

  -- The other way: what holds for each choice holds for the best.
  module _ (Fine : Near n → Set) (t : Ledger n) (z : Nat) (one : (a : Near n) → Fine a → low (snd a) ≤ z) (two : (a b : Near n) → Fine a → Fine b → gives t a b ≤ z) where

    All : List (Near n) → Set
    All []       = ⊤
    All (a ∷ as) = Fine a × All as

    seconds-least : (a : Near n) (bs : List (Near n)) (best : Nat) → Fine a → All bs → best ≤ z → seconds t a bs best ≤ z
    seconds-least a []       best f _        p = p
    seconds-least a (b ∷ bs) best f (g , gs) p = seconds-least a bs (with-two t a b best) f gs (with-two-least t a b best z p (two a b f g))

    firsts-least : (as : List (Near n)) (best : Nat) → All as → best ≤ z → firsts t as best ≤ z
    firsts-least []       best _        p = p
    firsts-least (a ∷ as) best (f , fs) p = firsts-least as (seconds t a as best) fs (seconds-least a as best f fs p)

    largest-low-least : (as : List (Near n)) → All as → largest-low as ≤ z
    largest-low-least []       _        = tt
    largest-low-least (a ∷ as) (f , fs) = larger-least (low (snd a)) (largest-low as) z (one a f) (largest-low-least as fs)

    discount-of-least : (as : List (Near n)) → All as → discount-of t as ≤ z
    discount-of-least as fs = firsts-least as (largest-low as) fs (largest-low-least as fs)

    near-all : {m : Nat} (ps : Family (Var n) m) (x : Var n) → ((i : Var m) → Fine (at ps i , look t (at ps i) x)) → All (near t ps x)
    near-all {zero}  _        x h = tt
    near-all {suc m} (ps , a) x h with low (look t a x)
    ... | zero  = near-all ps x (λ i → h (inr i))
    ... | suc _ = h (inl tt) , near-all ps x (λ i → h (inr i))

  near-of : Ledger n → Family (Var n) m → Var n → Var m → Near n
  near-of t ps x i = at ps i , look t (at ps i) x

  near-has : (t : Ledger n) (ps : Family (Var n) m) (x : Var n) (i : Var m) → (low (snd (near-of t ps x i)) ≡ 0) ⊎ (near-of t ps x i ∈ near t ps x)
  near-has {m = suc m} t (ps , a) x (inl _) with low (look t a x)
  ... | zero  = inl refl
  ... | suc _ = inr (inl refl)
  near-has {m = suc m} t (ps , a) x (inr i) with low (look t a x)
  ... | zero  = near-has t ps x i
  ... | suc _ = by (near-has t ps x i)
    where
    by : _ ⊎ (near-of t ps x i ∈ near t ps x) → _ ⊎ (near-of t ps x i ∈ ((a , look t a x) ∷ near t ps x))
    by (inl e) = inl e
    by (inr k) = inr (inr k)

-- The first one comes after the second one in the family.
Later : Var m → Var m → Set
Later {suc m} (inl _) (inl _) = ⊥
Later {suc m} (inl _) (inr _) = ⊤
Later {suc m} (inr _) (inl _) = ⊥
Later {suc m} (inr i) (inr j) = Later i j

private
  near-ordered : (t : Ledger n) (ps : Family (Var n) m) (x : Var n) (i j : Var m) → Later i j →
                 (low (snd (near-of t ps x i)) ≡ 0) ⊎ ((low (snd (near-of t ps x j)) ≡ 0) ⊎ Ordered (near-of t ps x i) (near-of t ps x j) (near t ps x))
  near-ordered {m = suc m} t (ps , a) x (inl _) (inr j) l with low (look t a x)
  ... | zero  = inl refl
  ... | suc _ = by (near-has t ps x j)
    where
    by : _ ⊎ (near-of t ps x j ∈ near t ps x) → _
    by (inl e) = inr (inl e)
    by (inr k) = inr (inr (inl (refl , k)))
  near-ordered {m = suc m} t (ps , a) x (inr i) (inr j) l with low (look t a x)
  ... | zero  = near-ordered t ps x i j l
  ... | suc _ = by (near-ordered t ps x i j l)
    where
    by : (_ ⊎ (_ ⊎ Ordered (near-of t ps x i) (near-of t ps x j) (near t ps x))) → _
    by (inl e)       = inl e
    by (inr (inl e)) = inr (inl e)
    by (inr (inr o)) = inr (inr (inr o))

  one-counts : (t : Ledger n) (ps : Family (Var n) m) (x : Var n) (i : Var m) → low (look t (at ps i) x) ≤ discount t ps x
  one-counts t ps x i = by (near-has t ps x i)
    where
    as = near t ps x
    by : _ → low (look t (at ps i) x) ≤ discount t ps x
    by (inl e) = subst (_≤ discount t ps x) (sym e) tt
    by (inr k) = ≤-trans (low (look t (at ps i) x)) (largest-low as) (discount t ps x) (largest-low-has (near-of t ps x i) as k) (firsts-up t as (largest-low as))

  two-count : (t : Ledger n) (ps : Family (Var n) m) (x : Var n) (i j : Var m) → Later i j → gives t (near-of t ps x i) (near-of t ps x j) ≤ discount t ps x
  two-count t ps x i j l = by (near-ordered t ps x i j l)
    where
    as = near t ps x
    p = low (look t (at ps i) x)
    q = low (look t (at ps j) x)
    k = possible t (near-of t ps x i) (near-of t ps x j)
    D = discount t ps x
    by : _ → ((p + q) - k) ≤ D
    by (inl e)       = ≤-trans ((p + q) - k) (p + q) D (less (p + q) k) (subst (λ p → p + q ≤ D) (sym e) (one-counts t ps x j))
    by (inr (inl e)) = ≤-trans ((p + q) - k) (p + q) D (less (p + q) k) (subst (λ q → p + q ≤ D) (sym e) (subst (_≤ D) (sym (+-zero p)) (one-counts t ps x i)))
    by (inr (inr o)) = firsts-has t (near-of t ps x i) (near-of t ps x j) as (largest-low as) o

------------------------------------------------------------------------
-- 4. The same plan: one parent is a choice as well, so nothing is lost. No ledger is refused here.

no-less-saved : (t : Ledger n) (F : Forest m) (ps : Family (Var n) m) → edges-low t F ps ≤ savings t ps
no-less-saved {m = zero}  t _             _        = tt
no-less-saved {m = suc m} t (F , nothing) (ps , x) = +-mono (edges-low t F ps) (savings t ps) 0 (discount t ps x) (no-less-saved t F ps) tt
no-less-saved {m = suc m} t (F , just i)  (ps , x) = +-mono (edges-low t F ps) (savings t ps) (low (look t (at ps i) x)) (discount t ps x) (no-less-saved t F ps) (one-counts t ps x i)

no-higher : (ns : Family Nat n) (t : Ledger n) (P : Plan 0 n) → highest (two-limits ns t P) ≤ highest (limits-with ns t P)
no-higher {n} ns t P = take-more (parts ns) (edges-low t (forest-of P) ps) (savings t ps) (no-less-saved t (forest-of P) ps)
  where ps = in-order P (everyone n)

same-lower : (ns : Family Nat n) (t : Ledger n) (P : Plan 0 n) → lowest (two-limits ns t P) ≡ lowest (limits-with ns t P)
same-lower ns t P = refl

------------------------------------------------------------------------
-- 5. A solved triple is used, and nothing else makes the number smaller than the pairs do.

private
  known-below : (a : Var n) (ts : List (Var n × Nat)) (z : Nat) → known-third a ts z ≤ z
  known-below a []             z = ≤-refl z
  known-below a ((b , v) ∷ ts) z = ≤-trans (known-third a ((b , v) ∷ ts) z) z′ z (known-below a ts z′) (by (same a b))
    where
    z′ = choose (same a b) (smaller v z) z
    by : (d : Bool) → choose d (smaller v z) z ≤ z
    by true  = snd (smaller-fits v z (smaller v z) (≤-refl (smaller v z)))
    by false = ≤-refl z

  known-has : (a : Var n) (v : Nat) (ts : List (Var n × Nat)) (z : Nat) → (a , v) ∈ ts → known-third a ts z ≤ v
  known-has a v ((b , w) ∷ ts) z (inl e) = subst (λ (b , w) → known-third a ((b , w) ∷ ts) z ≤ v) (sym e)
    (≤-trans (known-third a ((a , v) ∷ ts) z) (choose (same a a) (smaller v z) z) v (known-below a ts (choose (same a a) (smaller v z) z))
      (subst (λ d → choose d (smaller v z) z ≤ v) (sym (same-self a)) (fst (smaller-fits v z (smaller v z) (≤-refl (smaller v z))))))
  known-has a v ((b , w) ∷ ts) z (inr i) = known-has a v ts (choose (same a b) (smaller w z) z) i

------------------------------------------------------------------------

module Tight {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
             (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
             (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Pairs d Shows listed meet meet-exact number number-right using (Some ; some-at ; union ; shared ; one-step ; no-members)
  open Sides d Shows listed meet meet-exact number number-right using (meet-symmetric)
  open Sums meet number using (singles)
  module Old = Enclosed d Shows listed meet meet-exact number number-right

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    equally : (x y : X) → ((a : A) → Shows x a ⇔ Shows y a) → number x ≡ number y
    equally x y h = trans (sym (counted x)) (trans (as-long d (fst (listed x)) (fst (listed y)) (snd (listed x)) (snd (listed y)) h) (counted y))

  module _ {n : Nat} (xs : Family X n) where
    open Solve meet number xs (each number xs) using (solved)

    private
      N = each number xs
      of-pair   = Old.of-pair xs
      of-triple = Old.of-triple xs

    --------------------------------------------------------------------
    -- 6. A ledger is sound if it is right for CA30R, and no solved triple is below its number.

    Above : Var n → Var n → List (Var n × Nat) → Set
    Above b c []             = ⊤
    Above b c ((a , v) ∷ ts) = (of-triple a b c ≤ v) × Above b c ts

    Sound : Ledger n → Set
    Sound t = Old.Right xs t × ((b c : Var n) → Above b c (thirds (look t b c)))

    fresh-sound : Sound (fresh N)
    fresh-sound = Old.fresh-right xs , λ b c → subst (λ k → Above b c (thirds k)) (sym (trans (cong (λ row → at row c) (at-each (λ x → each (λ y → cell 0 (smaller x y) []) N) N b)) (at-each (λ y → cell 0 (smaller (at N b) y) []) N c))) tt

    solved-sound : (t : Ledger n) (q : Question n) → Sound t → Sound (solved t q)
    solved-sound t (pair a b) (r , h) = Old.solved-right xs t (pair a b) r
      , change-cell-keeps Q exact (change-cell exact t a b) b a (change-cell-keeps Q exact t a b h (h a b)) (change-cell-keeps Q exact t a b h (h a b) b a)
      where
      Q : Var n → Var n → Cell n → Set
      Q b c k = Above b c (thirds k)
      exact : Cell n → Cell n
      exact c = cell (of-pair a b) (of-pair a b) (thirds c)
    solved-sound t (triple a b c) (r , h) = Old.solved-right xs t (triple a b c) r
      , change-cell-keeps (λ b c k → Above b c (thirds k)) (λ p → cell (low p) (high p) ((a , of-triple a b c) ∷ thirds p)) t b c h (≤-refl (of-triple a b c) , h b c)

    all-solved : List (Question n) → Ledger n → Ledger n
    all-solved = Old.all-solved xs

    all-sound : (qs : List (Question n)) (t : Ledger n) → Sound t → Sound (all-solved qs t)
    all-sound []       t h = h
    all-sound (q ∷ qs) t h = all-sound qs (solved t q) (solved-sound t q h)

    private
      into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
      into x y v p q = snd (meet-exact x y v) (p , q)
      out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
      out x y v = fst (meet-exact x y v)

      turned : (a b x : Var n) → of-triple a b x ≡ of-triple b a x
      turned a b x = equally (meet (meet (at xs a) (at xs b)) (at xs x)) (meet (meet (at xs b) (at xs a)) (at xs x)) λ v → turn a b v , turn b a v
        where
        turn : (a b : Var n) (v : A) → Shows (meet (meet (at xs a) (at xs b)) (at xs x)) v → Shows (meet (meet (at xs b) (at xs a)) (at xs x)) v
        turn a b v s = let s′ , r = out (meet (at xs a) (at xs b)) (at xs x) v s ; p , q = out (at xs a) (at xs b) v s′ in into (meet (at xs b) (at xs a)) (at xs x) v (into (at xs b) (at xs a) v q p) r

      inside : (x y : X) → ((v : A) → Shows x v → Shows y v) → number x ≤ number y
      inside x y h = subst (_≤ number y) (counted x) (subst (size (fst (listed x)) ≤_) (counted y) (no-longer (fst (listed x)) (fst (listed y)) (fst (snd (listed x))) λ v i → snd (snd (snd (listed y)) v) (h v (fst (snd (snd (listed x)) v) i))))

    -- What is said to be possible for a triple is never too low.
    possible-enough : (t : Ledger n) → Sound t → (a b x : Var n) → of-triple a b x ≤ possible t (a , look t a x) (b , look t b x)
    possible-enough t (r , h) a b x = through b a (thirds (look t a x)) (h a x) (known-third a (thirds (look t b x)) z) (reflexive (turned a b x))
        (through a b (thirds (look t b x)) (h b x) z (≤-refl w) pairs)
      where
      w = of-triple a b x
      H = high (look t a b)
      I = high (look t a x)
      J = high (look t b x)
      z = smaller H (smaller I J)
      triple-of = meet (meet (at xs a) (at xs b)) (at xs x)
      a-pair : (c e : Var n) → ((v : A) → Shows triple-of v → Shows (meet (at xs c) (at xs e)) v) → w ≤ high (look t c e)
      a-pair c e k = ≤-trans w (of-pair c e) (high (look t c e)) (inside triple-of (meet (at xs c) (at xs e)) k) (fst (snd (r c e)))
      pairs : w ≤ z
      pairs = smaller-greatest H (smaller I J) w (a-pair a b λ v s → fst (out (meet (at xs a) (at xs b)) (at xs x) v s))
        (smaller-greatest I J w
          (a-pair a x λ v s → let s′ , q = out (meet (at xs a) (at xs b)) (at xs x) v s in into (at xs a) (at xs x) v (fst (out (at xs a) (at xs b) v s′)) q)
          (a-pair b x λ v s → let s′ , q = out (meet (at xs a) (at xs b)) (at xs x) v s in into (at xs b) (at xs x) v (snd (out (at xs a) (at xs b) v s′)) q))
      through : (e c : Var n) (ts : List (Var n × Nat)) → Above c x ts → (z : Nat) → w ≤ of-triple e c x → w ≤ z → w ≤ known-third e ts z
      through e c []             _       z k l = l
      through e c ((f , v) ∷ ts) (p , h) z k l = through e c ts h (choose (same e f) (smaller v z) z) k (by (same e f) refl)
        where
        by : (d : Bool) → same e f ≡ d → w ≤ choose d (smaller v z) z
        by true  q = smaller-greatest v z w (≤-trans w (of-triple e c x) v k (subst (λ f → of-triple f c x ≤ v) (sym (same-names e f q)) p)) l
        by false q = l

    --------------------------------------------------------------------
    -- 7. Two earlier members, and what X shares with either

    private
      either-of : (a b x : Var n) → Σ (List A) λ us → Listing d (λ v → Shows (meet (at xs a) (at xs x)) v ⊎ Shows (meet (at xs b) (at xs x)) v) us × (size us + of-triple a b x ≡ of-pair a x + of-pair b x)
      either-of a b x = us , snd U , trans (cong (size us +_) (sym (counted T)))
          (trans (either-and-both d (fst L) (fst M) us (fst (listed T)) (snd L) (snd M) (snd U) (listing-as d (fst (listed T)) all-three (snd (listed T)))) (trans (cong (_+ size (fst M)) (counted ax)) (cong (of-pair a x +_) (counted bx))))
        where
        ax = meet (at xs a) (at xs x)
        bx = meet (at xs b) (at xs x)
        T = meet (meet (at xs a) (at xs b)) (at xs x)
        L = listed ax
        M = listed bx
        U = united d (fst L) (fst M) (snd L) (snd M)
        us = fst U
        all-three : (v : A) → Shows T v ⇔ (Shows ax v × Shows bx v)
        all-three v = (λ s → let s′ , r = out (meet (at xs a) (at xs b)) (at xs x) v s ; p , q = out (at xs a) (at xs b) v s′ in into (at xs a) (at xs x) v p r , into (at xs b) (at xs x) v q r)
                    , λ (s , s′) → let p , r = out (at xs a) (at xs x) v s ; q , _ = out (at xs b) (at xs x) v s′ in into (meet (at xs a) (at xs b)) (at xs x) v (into (at xs a) (at xs b) v p q) r

      members : {m : Nat} → Family (Var n) m → Family X m
      members = each (at xs)

      common : {m : Nat} → Family (Var n) m → Var n → Nat
      common ps x = size (fst (shared (members ps) (at xs x)))

      earlier-shows : {m : Nat} (ps : Family (Var n) m) (i : Var m) (v : A) → Shows (at xs (at ps i)) v → Some (members ps) v
      earlier-shows ps i v p = snd (some-at (members ps) v) (i , subst (λ y → Shows y v) (sym (at-each (at xs) ps i)) p)

      is-common : {m : Nat} (ps : Family (Var n) m) (x : Var n) (us : List A) → Listing d (λ v → Some (members ps) v × Shows (at xs x) v) us → size us ≡ common ps x
      is-common ps x us U = as-long d us (fst S) U (snd S) λ v → (λ p → p) , λ p → p
        where S = shared (members ps) (at xs x)

    -- What is taken off for a member is in common with the earlier ones.
    discount-fits : (t : Ledger n) → Sound t → {m : Nat} (ps : Family (Var n) m) (x : Var n) → discount t ps x ≤ common ps x
    discount-fits t s ps x = discount-of-least Fine t K one two (near t ps x) (near-all Fine t K one two ps x λ i → refl , earlier-shows ps i)
      where
      K = common ps x
      S = shared (members ps) (at xs x)
      Fine : Near n → Set
      Fine (a , c) = (c ≡ look t a x) × ((v : A) → Shows (at xs a) v → Some (members ps) v)
      lows : (a : Var n) → low (look t a x) ≤ of-pair a x
      lows a = fst (fst s a x)
      shares : (a : Var n) → ((v : A) → Shows (at xs a) v → Some (members ps) v) → (v : A) → Shows (meet (at xs a) (at xs x)) v → v ∈ fst S
      shares a h v p = let q , r = out (at xs a) (at xs x) v p in snd (snd (snd S) v) (h v q , r)
      one : (a : Near n) → Fine a → low (snd a) ≤ K
      one (a , _) (refl , h) = ≤-trans (low (look t a x)) (of-pair a x) K (lows a) (subst (_≤ K) (counted (meet (at xs a) (at xs x)))
        (no-longer (fst L) (fst S) (fst (snd L)) λ v i → shares a h v (fst (snd (snd L) v) i)))
        where L = listed (meet (at xs a) (at xs x))
      two : (a b : Near n) → Fine a → Fine b → gives t a b ≤ K
      two (a , _) (b , _) (refl , h) (refl , k) = difference-least (low (look t a x) + low (look t b x)) (possible t (a , look t a x) (b , look t b x)) K
          (≤-trans (low (look t a x) + low (look t b x)) (of-pair a x + of-pair b x) (Q + K) (+-mono (low (look t a x)) (of-pair a x) (low (look t b x)) (of-pair b x) (lows a) (lows b))
            (subst (_≤ Q + K) (trans (+-comm (of-triple a b x) (size us)) (snd (snd E))) (+-mono (of-triple a b x) Q (size us) K (possible-enough t s a b x) few)))
        where
        Q = possible t (a , look t a x) (b , look t b x)
        E = either-of a b x
        us = fst E
        few : size us ≤ K
        few = no-longer us (fst S) (fst (fst (snd E))) λ v i → by v (fst (snd (fst (snd E)) v) i)
          where
          by : (v : A) → _ ⊎ _ → v ∈ fst S
          by v (inl p) = shares a h v p
          by v (inr p) = shares b k v p

    private
      turn : (u e k s x : Nat) → u + k ≡ s + x → u + (e + k) ≡ (s + e) + x
      turn u e k s x q = trans (arrange (u ∷ e ∷ k ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl) (trans (cong (e +_) q) (arrange (s ∷ e ∷ x ∷ []) (# 1 ⊕ (# 0 ⊕ # 2)) ((# 0 ⊕ # 1) ⊕ # 2) refl))

      -- One member more, whatever is taken off for it
      next-member : {m : Nat} (ps : Family (Var n) m) (x : Var n) (us : List A) → Listing d (Some {suc m} (members ps , at xs x)) us → (e : Nat) →
                    size us + (e + common ps x) ≡ (size (fst (union (members ps))) + e) + number (at xs x)
      next-member ps x us U e = turn (size us) e (common ps x) (size (fst (union (members ps)))) (number (at xs x)) (one-step (members ps) (at xs x) us U)

    -- union + what is taken off ≤ all members
    savings-fit : (t : Ledger n) → Sound t → {m : Nat} (ps : Family (Var n) m) (us : List A) → Listing d (Some (members ps)) us → size us + savings t ps ≤ singles (members ps)
    savings-fit t s {zero}  _        us U = subst (λ k → k + 0 ≤ 0) (sym (no-members us U)) tt
    savings-fit t s {suc m} (ps , x) us U =
      ≤-trans (size us + (savings t ps + discount t ps x)) (size us + (savings t ps + K)) (singles (members ps) + number (at xs x))
        (+-mono (size us) (size us) (savings t ps + discount t ps x) (savings t ps + K) (≤-refl (size us)) (+-mono (savings t ps) (savings t ps) (discount t ps x) K (≤-refl (savings t ps)) (discount-fits t s ps x)))
        (subst (_≤ singles (members ps) + number (at xs x)) (sym (next-member ps x us U (savings t ps)))
          (+-mono (size V + savings t ps) (singles (members ps)) (number (at xs x)) (number (at xs x)) (savings-fit t s ps V (snd (union (members ps)))) (≤-refl (number (at xs x)))))
      where
      K = common ps x
      V = fst (union (members ps))

    private
      same-family : {n : Nat} (xs ys : Family Y n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
      same-family {n = zero}  _        _        h = refl
      same-family {n = suc n} (xs , x) (ys , y) h = joined (same-family xs ys (λ i → h (inr i))) (h (inl tt))
        where
        joined : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
        joined refl refl = refl

      all-singles : {n : Nat} (xs : Family X n) → parts (each number xs) ≡ singles xs
      all-singles {zero}  _        = refl
      all-singles {suc n} (xs , x) = cong (_+ number x) (all-singles xs)

      in-place : (P : Plan 0 n) (v : Var (0 ⊹ n)) → at (in-order P (everyone n)) v ≡ name P v
      in-place P v = trans (at-in-order P (everyone n) v) (at-everyone n (name P v))

      plan-members : (P : Plan 0 n) → members (in-order P (everyone n)) ≡ in-order P xs
      plan-members P = same-family (members (in-order P (everyone n))) (in-order P xs) λ v →
        trans (at-each (at xs) (in-order P (everyone n)) v) (trans (cong (at xs) (in-place P v)) (sym (at-in-order P xs v)))

      member-of : (P : Plan 0 n) (v : Var (0 ⊹ n)) → at (members (in-order P (everyone n))) v ≡ at xs (name P v)
      member-of P v = trans (at-each (at xs) (in-order P (everyone n)) v) (cong (at xs) (in-place P v))

      in-any-order : (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Listing d (Some (members (in-order P (everyone n)))) us
      in-any-order P us = listing-as d us λ a →
          (λ s → let i , p = fst (some-at xs a) s in snd (some-at (members ps) a) (position P i , subst (λ x → Shows x a) (sym (trans (member-of P (position P i)) (cong (at xs) (name-position P i)))) p))
        , (λ s → let v , p = fst (some-at (members ps) a) s in snd (some-at xs a) (name P v , subst (λ x → Shows x a) (member-of P v) p))
        where ps = in-order P (everyone n)

      all-parts : (P : Plan 0 n) → singles (members (in-order P (everyone n))) ≡ parts N
      all-parts P = trans (cong singles (plan-members P)) (trans (singles-in-order meet number P xs) (sym (all-singles xs)))

    --------------------------------------------------------------------
    -- 8. Both limits are safe, for every sound ledger and every plan.

    two-enclosed : (t : Ledger n) → Sound t → (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → (lowest (two-limits N t P) ≤ size us) × (size us ≤ highest (two-limits N t P))
    two-enclosed t s P us U = fst (Old.enclosed xs t (fst s) P us U)
      , room (size us) (savings t ps) (parts N) (subst (size us + savings t ps ≤_) (all-parts P) (savings-fit t s ps us (in-any-order P us U)))
      where ps = in-order P (everyone n)

    -- Any questions at all, from the start
    after-questions : (qs : List (Question n)) (P : Plan 0 n) (us : List A) → Listing d (Some xs) us →
                      let k = two-limits N (all-solved qs (fresh N)) P in (lowest k ≤ size us) × (size us ≤ highest k)
    after-questions qs = two-enclosed (all-solved qs (fresh N)) (all-sound qs (fresh N) fresh-sound)

    --------------------------------------------------------------------
    -- 9. When the new limit is the number

    -- All that x shares with earlier members is in these two. They may be the same one.
    Held : {m : Nat} → Family (Var n) m → Var n → Set
    Held {m} ps x = ((v : A) → Some (members ps) v → Shows (at xs x) v → ⊥)
                  ⊎ Σ (Var m) λ i → Σ (Var m) λ j → (v : A) → Some (members ps) v → Shows (at xs x) v → Shows (at xs (at ps i)) v ⊎ Shows (at xs (at ps j)) v

    Twofold : {m : Nat} → Family (Var n) m → Set
    Twofold {zero}  _        = ⊤
    Twofold {suc m} (ps , x) = Twofold ps × Held ps x

    -- The ledger knows the pairs of the plan, and its triples: the later one of two first.
    Known : Ledger n → {m : Nat} → Family (Var n) m → Set
    Known t {zero}  _        = ⊤
    Known t {suc m} (ps , x) = Known t ps × (((i : Var m) → low (look t (at ps i) x) ≡ of-pair (at ps i) x)
                             × ((i j : Var m) → Later i j → possible t (near-of t ps x i) (near-of t ps x j) ≤ of-triple (at ps i) (at ps j) x))

    private
      which : {m : Nat} (i j : Var m) → (i ≡ j) ⊎ (Later i j ⊎ Later j i)
      which {suc m} (inl _) (inl _) = inl refl
      which {suc m} (inl _) (inr _) = inr (inl tt)
      which {suc m} (inr _) (inl _) = inr (inr tt)
      which {suc m} (inr i) (inr j) = by (which i j)
        where
        by : (i ≡ j) ⊎ (Later i j ⊎ Later j i) → (inr i ≡ inr j) ⊎ (Later i j ⊎ Later j i)
        by (inl e) = inl (cong inr e)
        by (inr l) = inr l

      all-taken : (t : Ledger n) {m : Nat} (ps : Family (Var n) m) (x : Var n) → ((i : Var m) → low (look t (at ps i) x) ≡ of-pair (at ps i) x) →
                  ((i j : Var m) → Later i j → possible t (near-of t ps x i) (near-of t ps x j) ≤ of-triple (at ps i) (at ps j) x) → Held ps x → common ps x ≤ discount t ps x
      all-taken t ps x p k (inl none) = reflexive-zero (empty-size d (fst S) λ v i → let s , q = fst (snd (snd S) v) i in none v s q)
        where
        S = shared (members ps) (at xs x)
        reflexive-zero : common ps x ≡ 0 → common ps x ≤ discount t ps x
        reflexive-zero e = subst (_≤ discount t ps x) (sym e) tt
      all-taken t {m} ps x p k (inr (i , j , h)) = by (which i j)
        where
        S = shared (members ps) (at xs x)
        K = common ps x
        D = discount t ps x
        two : (i j : Var m) → Later i j → ((v : A) → Some (members ps) v → Shows (at xs x) v → Shows (at xs (at ps i)) v ⊎ Shows (at xs (at ps j)) v) → K ≤ D
        two i j l h = ≤-trans K ((low (look t a x) + low (look t b x)) - Q) D (room K Q (low (look t a x) + low (look t b x)) (subst (K + Q ≤_) (sym (sums (p i) (p j)))
            (subst (K + Q ≤_) (snd (snd E)) (+-mono K (size us) Q (of-triple a b x) many (k i j l))))) (two-count t ps x i j l)
          where
          a = at ps i
          b = at ps j
          Q = possible t (near-of t ps x i) (near-of t ps x j)
          E = either-of a b x
          us = fst E
          sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
          sums refl refl = refl
          many : K ≤ size us
          many = no-longer (fst S) us (fst (snd S)) λ v i → let s , q = fst (snd (snd S) v) i in snd (snd (fst (snd E)) v) (to v q (h v s q))
            where
            to : (v : A) → Shows (at xs x) v → Shows (at xs a) v ⊎ Shows (at xs b) v → Shows (meet (at xs a) (at xs x)) v ⊎ Shows (meet (at xs b) (at xs x)) v
            to v q (inl r) = inl (into (at xs a) (at xs x) v r q)
            to v q (inr r) = inr (into (at xs b) (at xs x) v r q)
        by : (i ≡ j) ⊎ (Later i j ⊎ Later j i) → K ≤ D
        by (inr (inl l)) = two i j l h
        by (inr (inr l)) = two j i l λ v s q → swap (h v s q)
          where
          swap : {P Q : Set} → P ⊎ Q → Q ⊎ P
          swap (inl p) = inr p
          swap (inr q) = inl q
        by (inl e) = ≤-trans K (low (look t (at ps i) x)) D (subst (K ≤_) (sym (p i)) (subst (K ≤_) (counted (meet (at xs (at ps i)) (at xs x)))
            (no-longer (fst S) (fst L) (fst (snd S)) λ v k → let s , q = fst (snd (snd S) v) k in snd (snd (snd L) v) (into (at xs (at ps i)) (at xs x) v (one (h v s q)) q)))) (one-counts t ps x i)
          where
          L = listed (meet (at xs (at ps i)) (at xs x))
          one : {v : A} → Shows (at xs (at ps i)) v ⊎ Shows (at xs (at ps j)) v → Shows (at xs (at ps i)) v
          one (inl r) = r
          one {v} (inr r) = subst (λ j → Shows (at xs (at ps j)) v) (sym e) r

    savings-all : (t : Ledger n) → Sound t → {m : Nat} (ps : Family (Var n) m) (us : List A) → Listing d (Some (members ps)) us → Known t ps → Twofold ps →
                  size us + savings t ps ≡ singles (members ps)
    savings-all t s {zero}  _        us U _             _        = trans (+-zero (size us)) (no-members us U)
    savings-all t s {suc m} (ps , x) us U (k , p , q) (h , o) =
      trans (cong (λ e → size us + (savings t ps + e)) (both-ways (discount t ps x) (common ps x) (discount-fits t s ps x) (all-taken t ps x p q o)))
        (trans (next-member ps x us U (savings t ps)) (cong (_+ number (at xs x)) (savings-all t s ps (fst (union (members ps))) (snd (union (members ps))) k h)))

    -- With a ledger that knows the plan, the limit is the number.
    exactly-the-number : (t : Ledger n) → Sound t → (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Known t (in-order P (everyone n)) → Twofold (in-order P (everyone n)) →
                         highest (two-limits N t P) ≡ size us
    exactly-the-number t s P us U k h = subst (λ all → (all - savings t ps) ≡ size us) (trans (savings-all t s ps us (in-any-order P us U) k h) (all-parts P)) (take-off (size us) (savings t ps))
      where
      ps = in-order P (everyone n)
      take-off : (u e : Nat) → ((u + e) - e) ≡ u
      take-off u zero    = +-zero u
      take-off u (suc e) = trans (cong (_- suc e) (+-suc u e)) (take-off u e)

    -- Up to three members in a row always hold what they share.
    three-twofold : {m : Nat} → m ≤ 3 → (ps : Family (Var n) m) → Twofold ps
    three-twofold {zero}                         l _                    = tt
    three-twofold {suc zero}                     l (_ , x)              = tt , inl λ v s _ → s
    three-twofold {suc (suc zero)}               l ((_ , a) , x)        = (tt , inl λ v s _ → s) , inr (inl tt , inl tt , λ { v (inr p) _ → inl p })
    three-twofold {suc (suc (suc zero))}         l (((_ , a) , b) , x)  = ((tt , inl λ v s _ → s) , inr (inl tt , inl tt , λ { v (inr p) _ → inl p }))
                                                                        , inr (inr (inl tt) , inl tt , λ { v (inl (inr p)) _ → inl p ; v (inr p) _ → inr p })
    three-twofold {suc (suc (suc (suc m)))}      l _                    = ⊥-elim l

    --------------------------------------------------------------------
    -- 10. A ledger knows the plan once its questions are solved, among any others in any order.

    private
      solved-pair : (t : Ledger n) (a b : Var n) → low (look (solved t (pair a b)) a b) ≡ of-pair a b
      solved-pair t a b = by (look-at exact (change-cell exact t a b) b a a b)
        where
        exact : Cell n → Cell n
        exact c = cell (of-pair a b) (of-pair a b) (thirds c)
        by : _ → low (look (solved t (pair a b)) a b) ≡ of-pair a b
        by (inl e)       = trans (cong low e) (cong low (looked-at exact t a b))
        by (inr (_ , e)) = cong low e

      pair-stays : (t : Ledger n) (q : Question n) (a b : Var n) → low (look t a b) ≡ of-pair a b → low (look (solved t q) a b) ≡ of-pair a b
      pair-stays t (triple c e f) a b h = by (look-at (λ p → cell (low p) (high p) ((c , of-triple c e f) ∷ thirds p)) t e f a b)
        where
        by : _ → low (look (solved t (triple c e f)) a b) ≡ of-pair a b
        by (inl e)       = trans (cong low e) h
        by (inr (_ , e)) = trans (cong low e) h
      pair-stays t (pair c e) a b h = second (look-at exact (change-cell exact t c e) e c a b)
        where
        exact : Cell n → Cell n
        exact k = cell (of-pair c e) (of-pair c e) (thirds k)
        first : _ → low (look (change-cell exact t c e) a b) ≡ of-pair a b
        first (inl k)             = trans (cong low k) h
        first (inr ((p , q) , k)) = trans (cong low k) (sym (names p q))
          where
          names : a ≡ c → b ≡ e → of-pair a b ≡ of-pair c e
          names refl refl = refl
        second : _ → low (look (solved t (pair c e)) a b) ≡ of-pair a b
        second (inl k)             = trans (cong low k) (first (look-at exact t c e a b))
        second (inr ((p , q) , k)) = trans (cong low k) (names p q)
          where
          names : a ≡ e → b ≡ c → of-pair c e ≡ of-pair a b
          names refl refl = meet-symmetric (at xs c) (at xs e)

      Found : Ledger n → Var n → Var n → Var n → Set
      Found t a b x = (a , of-triple a b x) ∈ thirds (look t b x)

      solved-triple : (t : Ledger n) (a b x : Var n) → Found (solved t (triple a b x)) a b x
      solved-triple t a b x = subst (λ k → (a , of-triple a b x) ∈ thirds k) (sym (looked-at (λ p → cell (low p) (high p) ((a , of-triple a b x) ∷ thirds p)) t b x)) (inl refl)

      triple-stays : (t : Ledger n) (q : Question n) (a b x : Var n) → Found t a b x → Found (solved t q) a b x
      triple-stays t (triple c e f) a b x h = by (look-at (λ p → cell (low p) (high p) ((c , of-triple c e f) ∷ thirds p)) t e f b x)
        where
        by : _ → Found (solved t (triple c e f)) a b x
        by (inl k)       = subst (λ k → (a , of-triple a b x) ∈ thirds k) (sym k) h
        by (inr (_ , k)) = subst (λ k → (a , of-triple a b x) ∈ thirds k) (sym k) (inr h)
      triple-stays t (pair c e) a b x h = then (look-at exact (change-cell exact t c e) e c b x) (then (look-at exact t c e b x) h)
        where
        exact : Cell n → Cell n
        exact k = cell (of-pair c e) (of-pair c e) (thirds k)
        then : {k k′ : Cell n} {R : Set} → (k ≡ k′) ⊎ (R × (k ≡ exact k′)) → (a , of-triple a b x) ∈ thirds k′ → (a , of-triple a b x) ∈ thirds k
        then (inl q)       i = subst (λ k → (a , of-triple a b x) ∈ thirds k) (sym q) i
        then (inr (_ , q)) i = subst (λ k → (a , of-triple a b x) ∈ thirds k) (sym q) i

      -- What a question brings about, and no other one undoes, holds at the end.
      lasting : (G : Ledger n → Set) (q : Question n) → ((t : Ledger n) → G (solved t q)) → ((t : Ledger n) (r : Question n) → G t → G (solved t r)) →
                (qs : List (Question n)) (t : Ledger n) → q ∈ qs → G (all-solved qs t)
      lasting G q new stays (r ∷ qs) t (inl e) = on qs (solved t r) (subst (λ q → G (solved t q)) (sym e) (new t))
        where
        on : (qs : List (Question n)) (t : Ledger n) → G t → G (all-solved qs t)
        on []       t g = g
        on (q ∷ qs) t g = on qs (solved t q) (stays t q g)
      lasting G q new stays (r ∷ qs) t (inr i) = lasting G q new stays qs (solved t r) i

    -- Each pair of the plan, and each triple with its last member at the end
    All-asked : List (Question n) → {m : Nat} → Family (Var n) m → Set
    All-asked qs {zero}  _        = ⊤
    All-asked qs {suc m} (ps , x) = All-asked qs ps × (((i : Var m) → (pair (at ps i) x ∈ qs) ⊎ (pair x (at ps i) ∈ qs))
                                  × ((i j : Var m) → Later i j → (triple (at ps j) (at ps i) x ∈ qs) ⊎ (triple (at ps i) (at ps j) x ∈ qs)))

    asked-known : (qs : List (Question n)) (t : Ledger n) {m : Nat} (ps : Family (Var n) m) → All-asked qs ps → Known (all-solved qs t) ps
    asked-known qs t {zero}  _        h           = tt
    asked-known qs t {suc m} (ps , x) (h , p , q) = asked-known qs t ps h , (λ i → a-pair i (p i)) , λ i j l → a-triple i j (q i j l)
      where
      T = all-solved qs t
      a-pair : (i : Var m) → _ → low (look T (at ps i) x) ≡ of-pair (at ps i) x
      a-pair i (inl k) = lasting (λ t → low (look t (at ps i) x) ≡ of-pair (at ps i) x) (pair (at ps i) x) (λ t → solved-pair t (at ps i) x) (λ t r → pair-stays t r (at ps i) x) qs t k
      a-pair i (inr k) = lasting (λ t → low (look t (at ps i) x) ≡ of-pair (at ps i) x) (pair x (at ps i))
        (λ t → trans (cong low (looked-at (λ c → cell (of-pair x (at ps i)) (of-pair x (at ps i)) (thirds c)) (change-cell (λ c → cell (of-pair x (at ps i)) (of-pair x (at ps i)) (thirds c)) t x (at ps i)) (at ps i) x)) (meet-symmetric (at xs x) (at xs (at ps i)))) (λ t r → pair-stays t r (at ps i) x) qs t k
      a-triple : (i j : Var m) → _ → possible T (near-of T ps x i) (near-of T ps x j) ≤ of-triple (at ps i) (at ps j) x
      a-triple i j (inl k) = subst (possible T (near-of T ps x i) (near-of T ps x j) ≤_) (turned b a x)
          (known-has b (of-triple b a x) (thirds (look T a x)) (known-third a (thirds (look T b x)) (smaller (high (look T a b)) (smaller (high (look T a x)) (high (look T b x)))))
            (lasting (λ t → Found t b a x) (triple b a x) (λ t → solved-triple t b a x) (λ t r → triple-stays t r b a x) qs t k))
        where
        a = at ps i
        b = at ps j
      a-triple i j (inr k) = ≤-trans (known-third b (thirds (look T a x)) z′) z′ (of-triple a b x) (known-below b (thirds (look T a x)) z′)
          (known-has a (of-triple a b x) (thirds (look T b x)) z (lasting (λ t → Found t a b x) (triple a b x) (λ t → solved-triple t a b x) (λ t r → triple-stays t r a b x) qs t k))
        where
        a = at ps i
        b = at ps j
        z = smaller (high (look T a b)) (smaller (high (look T a x)) (high (look T b x)))
        z′ = known-third a (thirds (look T b x)) z

    exact-after : (qs : List (Question n)) (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → All-asked qs (in-order P (everyone n)) → Twofold (in-order P (everyone n)) →
                  highest (two-limits N (all-solved qs (fresh N)) P) ≡ size us
    exact-after qs P us U h = exactly-the-number (all-solved qs (fresh N)) (all-sound qs (fresh N) fresh-sound) P us U (asked-known qs (fresh N) (in-order P (everyone n)) h)

    --------------------------------------------------------------------
    -- 11. The program. What it does with its ledger is to solve questions, and it pays for each.

    Reaches : State n → State n → Set
    Reaches s s′ = Σ (List (Question n)) λ qs → (ledger s′ ≡ all-solved qs (ledger s)) × (size qs + left s′ ≡ left s)

    private
      stay : (s : State n) → Reaches s s
      stay s = [] , refl , refl

      all-solved-++ : (qs rs : List (Question n)) (t : Ledger n) → all-solved (qs ++ rs) t ≡ all-solved rs (all-solved qs t)
      all-solved-++ []       rs t = refl
      all-solved-++ (q ∷ qs) rs t = all-solved-++ qs rs (solved t q)

      size-++ : (qs rs : List (Question n)) → size (qs ++ rs) ≡ size qs + size rs
      size-++ []       rs = refl
      size-++ (_ ∷ qs) rs = cong suc (size-++ qs rs)

      on-and-on : (s s′ s″ : State n) → Reaches s s′ → Reaches s′ s″ → Reaches s s″
      on-and-on s s′ s″ (qs , e , p) (rs , f , q) = (qs ++ rs) , trans f (trans (cong (all-solved rs) e) (sym (all-solved-++ qs rs (ledger s))))
        , trans (cong (_+ left s″) (size-++ qs rs)) (trans (+-assoc (size qs) (size rs) (left s″)) (trans (cong (size qs +_) q) p))

    open Solve meet number xs N using (run-of ; reached ; known ; Run ; run ; round ; spend ; begin ; narrower)
    open Both meet number xs N using (Result ; result ; final ; unspent ; finish ; solve)

    module _ (goal : Nat) where
      open Settle meet number xs N goal

      settle-reaches : (x : Var n) (best : Nat) (ws : List (Wanted n)) (s : Progress n) → Reaches (now s) (now (settle x best ws s))
      settle-reaches x best []       s = stay (now s)
      settle-reaches x best (w ∷ ws) (progress saved (state zero t))    = stay (state zero t)
      settle-reaches x best (w ∷ ws) (progress saved (state (suc k) t)) with (goal ≤ᵇ saved) || (promise w ≤ᵇ best)
      ... | true  = stay (state (suc k) t)
      ... | false = let qs , e , p = settle-reaches x b ws (progress (saved + (b - best)) (state k (solved t (triple (earlier w) (later w) x)))) in triple (earlier w) (later w) x ∷ qs , e , cong suc p
        where b = larger best (both w - of-three (earlier w) (later w) x)

      settle-all-reaches : {m : Nat} (ps : Family (Var n) m) (s : Progress n) → Reaches (now s) (now (settle-all ps s))
      settle-all-reaches {zero}  _        s = stay (now s)
      settle-all-reaches {suc m} (ps , x) s = on-and-on (now s) (now s′) (now (settle-member ps x s′)) (settle-all-reaches ps s)
          (settle-reaches x (discount-of t as) (all-wanted N t x (discount-of t as) as) s′)
        where
        s′ = settle-all ps s
        t = ledger (now s′)
        as = near t ps x

    private
      spend-reaches : (qs : List (Question n)) (s : State n) → Reaches s (spend qs s)
      spend-reaches qs s = Old.asked xs qs s , Old.spend-is xs qs s , Old.paid xs qs s

      round-reaches : (questions : Family Nat n → Ledger n → List (Question n)) (s : State n) (r : Run) → Reaches s (reached r) → Reaches s (reached (round questions r))
      round-reaches questions s (run-of (state zero t) k)    h = h
      round-reaches questions s (run-of (state (suc a) t) k) h with highest k ≤ᵇ lowest k
      ... | true  = h
      ... | false = on-and-on s (state (suc a) t) (spend (questions N t) (state (suc a) t)) h (spend-reaches (questions N t) (state (suc a) t))

    run-reaches : (allowed : Nat) → Reaches (state allowed (fresh N)) (reached (run allowed))
    run-reaches allowed = round-reaches along-plan s (round others (round star (begin allowed))) (round-reaches others s (round star (begin allowed)) (round-reaches star s (begin allowed) (stay s)))
      where s = state allowed (fresh N)

    finish-reaches : (r : Run) → Reaches (reached r) (reached (final (finish r)))
    finish-reaches (run-of s k) with highest k ≤ᵇ lowest k
    ... | true  = stay s
    ... | false with highest (narrower k (two-limits N (ledger s) (planned (ledger s)))) ≤ᵇ lowest (narrower k (two-limits N (ledger s) (planned (ledger s))))
    ... | true  = stay s
    ... | false = settle-all-reaches (parts N - lowest (narrower k (two-limits N (ledger s) (planned (ledger s))))) ps (progress (savings (ledger s) ps) s)
      where ps = in-order (planned (ledger s)) (everyone n)

    -- Never more than was allowed, and CA30R's way has what it would have alone
    solve-reaches : (allowed : Nat) → Reaches (state allowed (fresh N)) (reached (final (solve allowed)))
    solve-reaches allowed = on-and-on (state allowed (fresh N)) (reached (run allowed)) (reached (final (solve allowed))) (run-reaches allowed) (finish-reaches (run allowed))

    unspent-is : (allowed : Nat) → unspent (solve allowed) ≡ left (reached (run allowed))
    unspent-is allowed = refl

    -- The limits are never worse than CA30R's with the same allowance.
    Within : Limits → Limits → Set
    Within k k′ = (lowest k′ ≤ lowest k) × (highest k ≤ highest k′)

    private
      narrower-within : (k k′ : Limits) → Within (narrower k k′) k
      narrower-within k k′ = larger-first (lowest k) (lowest k′) , fst (smaller-fits (highest k) (highest k′) (smaller (highest k) (highest k′)) (≤-refl (smaller (highest k) (highest k′))))

      within-trans : (k k′ k″ : Limits) → Within k k′ → Within k′ k″ → Within k k″
      within-trans k k′ k″ (p , q) (p′ , q′) = ≤-trans (lowest k″) (lowest k′) (lowest k) p′ p , ≤-trans (highest k) (highest k′) (highest k″) q q′

    finish-within : (r : Run) → Within (known (final (finish r))) (known r)
    finish-within (run-of s k) with highest k ≤ᵇ lowest k
    ... | true  = ≤-refl (lowest k) , ≤-refl (highest k)
    ... | false with highest (narrower k (two-limits N (ledger s) (planned (ledger s)))) ≤ᵇ lowest (narrower k (two-limits N (ledger s) (planned (ledger s))))
    ... | true  = narrower-within k (two-limits N (ledger s) (planned (ledger s)))
    ... | false = within-trans (narrower k₁ k₂) k₁ k (narrower-within k₁ k₂) (narrower-within k (two-limits N (ledger s) P))
      where
      P = planned (ledger s)
      ps = in-order P (everyone n)
      k₁ = narrower k (two-limits N (ledger s) P)
      k₂ = two-limits N (ledger (now (Settle.settle-all meet number xs N (parts N - lowest k₁) ps (progress (savings (ledger s) ps) s)))) P

    solve-within : (allowed : Nat) → Within (known (final (solve allowed))) (known (run allowed))
    solve-within allowed = finish-within (run allowed)

    module _ (us : List A) (U : Listing d (Some xs) us) where

      Around : Limits → Set
      Around k = (lowest k ≤ size us) × (size us ≤ highest k)

      private
        narrower-around : (k k′ : Limits) → Around k → Around k′ → Around (narrower k k′)
        narrower-around k k′ (l , u) (l′ , u′) = larger-least (lowest k) (lowest k′) (size us) l l′ , smaller-greatest (highest k) (highest k′) (size us) u u′

        reached-sound : (s s′ : State n) → Reaches s s′ → Sound (ledger s) → Sound (ledger s′)
        reached-sound s s′ (qs , e , _) h = subst Sound (sym e) (all-sound qs (ledger s) h)

      finish-around : (r : Run) → Sound (ledger (reached r)) → Around (known r) → Around (known (final (finish r)))
      finish-around (run-of s k) h g with highest k ≤ᵇ lowest k
      ... | true  = g
      ... | false with highest (narrower k (two-limits N (ledger s) (planned (ledger s)))) ≤ᵇ lowest (narrower k (two-limits N (ledger s) (planned (ledger s))))
      ... | true  = narrower-around k (two-limits N (ledger s) (planned (ledger s))) g (two-enclosed (ledger s) h (planned (ledger s)) us U)
      ... | false = narrower-around k₁ (two-limits N (ledger s′) P) (narrower-around k (two-limits N (ledger s) P) g (two-enclosed (ledger s) h P us U))
              (two-enclosed (ledger s′) (reached-sound s s′ (settle-all-reaches (parts N - lowest k₁) ps (progress (savings (ledger s) ps) s)) h) P us U)
        where
        P = planned (ledger s)
        ps = in-order P (everyone n)
        k₁ = narrower k (two-limits N (ledger s) P)
        s′ = now (Settle.settle-all meet number xs N (parts N - lowest k₁) ps (progress (savings (ledger s) ps) s))

      solve-around : (allowed : Nat) → Around (known (final (solve allowed)))
      solve-around allowed = finish-around (run allowed) (reached-sound (state allowed (fresh N)) (reached (run allowed)) (run-reaches allowed) fresh-sound) (snd (Old.run-good xs us U allowed))

------------------------------------------------------------------------
-- CA27F's blocks

module OfBlocks {j : Nat} = Tight (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) where

  -- However many solves are allowed
  union-within : (allowed : Nat) → (lowest (Blocks.tighter allowed as) ≤ size us) × (size us ≤ highest (Blocks.tighter allowed as))
  union-within = OfBlocks.solve-around as us U

  -- Three blocks or fewer, with the questions of the plan among those solved: the number
  three-exact : n ≤ 3 → (qs : List (Question n)) (P : Plan 0 n) → OfBlocks.All-asked as qs (in-order P (everyone n)) →
                highest (two-limits (each tuples as) (OfBlocks.all-solved as qs (fresh (each tuples as))) P) ≡ size us
  three-exact l qs P h = OfBlocks.exact-after as qs P us U h (OfBlocks.three-twofold as (subst (_≤ 3) (sym (same-size n)) l) (in-order P (everyone n)))
    where
    same-size : (n : Nat) → 0 ⊹ n ≡ n
    same-size n = go 0 n
      where
      go : (m k : Nat) → m ⊹ k ≡ m + k
      go m zero    = sym (+-zero m)
      go m (suc k) = trans (go (suc m) k) (sym (+-suc m k))

never-worse : {j n : Nat} (as : Family (Block j) n) (allowed : Nat) → let k = Blocks.tighter allowed as ; k′ = CA30R.Spend.Blocks.bounded allowed as in (lowest k′ ≤ lowest k) × (highest k ≤ highest k′)
never-worse as allowed = OfBlocks.solve-within as allowed
