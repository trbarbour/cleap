{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38E, sets of occurrences as one bit for each. Two lists of the same occurrences in different orders are one set, and equal sets can be
-- told from different ones. So "distinct" is about sets here, not about lists.
--
-- * Different sets of k that lie in a set of m: at most m choose k (`at-most-choices`).
-- * If all of them have the same occurrence: at most m - 1 choose k - 1 (`with-pivot`). This is the counting in the pivot bound.
module CA38E.Subsets where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-mono)
open import CA13H.Language using (Val ; Var ; look)
open import CA15C.Finite using (size)
open import CA35D.Right using (All-in)
open import CA37E.Rows using (among ; one-less)
open import CA37F.Right using (Differ)

private variable
  A B : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Sets

bit : Bool → Nat
bit true  = 1
bit false = 0

-- How many occurrences are in it
many : Val n → Nat
many {zero}  _       = 0
many {suc n} (S , b) = bit b + many S

none : Val n
none {zero}  = tt
none {suc n} = none , false

put : Var n → Val n → Val n
put {suc n} (inl _) (S , b) = S , true
put {suc n} (inr i) (S , b) = put i S , b

set-of : List (Var n) → Val n
set-of []       = none
set-of (a ∷ as) = put a (set-of as)

-- Each occurrence in S is in h.
Within : Val n → Val n → Set
Within {zero}  _       _       = ⊤
Within {suc n} (S , c) (h , b) = Within S h × (c ≡ true → b ≡ true)

private
  no : true ≡ false → ⊥
  no ()

  pair : {S T : Val n} {a b : Bool} → S ≡ T → a ≡ b → _≡_ {A = Val (suc n)} (S , a) (T , b)
  pair refl refl = refl

  bits-same : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bits-same true  b     f g = sym (f refl)
  bits-same false true  f g = g refl
  bits-same false false f g = refl

within-if : (S h : Val n) → ((i : Var n) → look n S i ≡ true → look n h i ≡ true) → Within S h
within-if {zero}  _       _       f = tt
within-if {suc n} (S , c) (h , b) f = within-if S h (λ i → f (inr i)) , f (inl tt)

within-at : (S h : Val n) → Within S h → (i : Var n) → look n S i ≡ true → look n h i ≡ true
within-at {suc n} (S , c) (h , b) (w , f) (inl _) = f
within-at {suc n} (S , c) (h , b) (w , f) (inr i) = within-at S h w i

-- The same occurrences, the same set
same-set : (S T : Val n) → Within S T → Within T S → S ≡ T
same-set {zero}  _       _       _       _       = refl
same-set {suc n} (S , c) (T , b) (v , f) (w , g) = pair (same-set S T v w) (bits-same c b f g)

put-there : (a : Var n) (S : Val n) → look n (put a S) a ≡ true
put-there {suc n} (inl _) S       = refl
put-there {suc n} (inr a) (S , _) = put-there a S

put-keeps : (a i : Var n) (S : Val n) → look n S i ≡ true → look n (put a S) i ≡ true
put-keeps {suc n} (inl _) (inl _) S       e = refl
put-keeps {suc n} (inl _) (inr i) S       e = e
put-keeps {suc n} (inr a) (inl _) S       e = e
put-keeps {suc n} (inr a) (inr i) (S , _) e = put-keeps a i S e

put-only : (a i : Var n) (S : Val n) → look n (put a S) i ≡ true → (a ≡ i) ⊎ (look n S i ≡ true)
put-only {suc n} (inl _) (inl _) S       e = inl refl
put-only {suc n} (inl _) (inr i) S       e = inr e
put-only {suc n} (inr a) (inl _) S       e = inr e
put-only {suc n} (inr a) (inr i) (S , _) e = by (put-only a i S e)
  where
  by : _ → _
  by (inl p) = inl (cong inr p)
  by (inr q) = inr q

private
  nobody : (i : Var n) → look n none i ≡ true → ⊥
  nobody {suc n} (inl _) ()
  nobody {suc n} (inr i) e = nobody i e

-- What is in the list is in the set, and nothing else.
listed-in-set : (as : List (Var n)) (i : Var n) → i ∈ as → look n (set-of as) i ≡ true
listed-in-set (a ∷ as) i (inl refl) = put-there a (set-of as)
listed-in-set (a ∷ as) i (inr m)    = put-keeps a i (set-of as) (listed-in-set as i m)

set-in-list : {P : Var n → Set} (as : List (Var n)) → All-in P as → (i : Var n) → look n (set-of as) i ≡ true → P i
set-in-list []       _       i e = ⊥-elim (nobody i e)
set-in-list {P = P} (a ∷ as) (p , ps) i e = by (put-only a i (set-of as) e)
  where
  by : _ → P i
  by (inl q) = subst P q p
  by (inr r) = set-in-list as ps i r

-- Two lists of the same occurrences, in any order
any-order : (as bs : List (Var n)) → All-in (_∈ bs) as → All-in (_∈ as) bs → set-of as ≡ set-of bs
any-order as bs f g = same-set _ _ (within-if _ _ λ i e → listed-in-set bs i (set-in-list as f i e)) (within-if _ _ λ i e → listed-in-set as i (set-in-list bs g i e))

private
  put-new : (a : Var n) (S : Val n) → look n S a ≡ false → many (put a S) ≡ suc (many S)
  put-new {suc n} (inl _) (S , false) _ = refl
  put-new {suc n} (inl _) (S , true)  ()
  put-new {suc n} (inr a) (S , true)  e = cong suc (put-new a S e)
  put-new {suc n} (inr a) (S , false) e = put-new a S e

-- Different occurrences are all counted.
as-many : (as : List (Var n)) → Differ as → many (set-of as) ≡ size as
as-many {n} []       _       = nothing-in n
  where
  nothing-in : (n : Nat) → many (none {n}) ≡ 0
  nothing-in zero    = refl
  nothing-in (suc n) = nothing-in n
as-many {n} (a ∷ as) (d , ds) = trans (put-new a (set-of as) (by (look n (set-of as) a) refl)) (cong suc (as-many as ds))
  where
  by : (b : Bool) → look n (set-of as) a ≡ b → look n (set-of as) a ≡ false
  by false e = e
  by true  e = ⊥-elim (set-in-list as d a e refl)

-- Who is in a set is counted.
someone : (S : Val n) (i : Var n) → look n S i ≡ true → 1 ≤ many S
someone {suc n} (S , true)  (inl _) e = tt
someone {suc n} (S , false) (inl _) ()
someone {suc n} (S , true)  (inr i) e = tt
someone {suc n} (S , false) (inr i) e = someone S i e

------------------------------------------------------------------------
-- 2. Different sets

Apart : List A → Set
Apart []       = ⊤
Apart (a ∷ as) = All-in (λ b → a ≡ b → ⊥) as × Apart as

private
  each-with : {P Q : A → Set} (as : List A) → ((a : A) → P a → Q a) → All-in P as → All-in Q as
  each-with []       f _        = tt
  each-with (a ∷ as) f (p , ps) = f a p , each-with as f ps

  same-bit : Bool → Bool → Bool
  same-bit true  b = b
  same-bit false b = choose-not b
    where
    choose-not : Bool → Bool
    choose-not true  = false
    choose-not false = true

  keep : Bool → A → List A → List A
  keep true  a as = a ∷ as
  keep false a as = as

  -- Those with this last bit, without it
  ending : Bool → List (Val (suc n)) → List (Val n)
  ending b []             = []
  ending b ((S , c) ∷ Ss) = keep (same-bit b c) S (ending b Ss)

  in-two : (Ss : List (Val (suc n))) → size Ss ≡ size (ending true Ss) + size (ending false Ss)
  in-two []                 = refl
  in-two ((S , true)  ∷ Ss) = cong suc (in-two Ss)
  in-two ((S , false) ∷ Ss) = trans (cong suc (in-two Ss)) (sym (shift (size (ending true Ss)) _))
    where
    shift : (a b : Nat) → a + suc b ≡ suc (a + b)
    shift zero    b = refl
    shift (suc a) b = cong suc (shift a b)

  all-ending : {P : Val (suc n) → Set} (b : Bool) (Ss : List (Val (suc n))) → All-in P Ss → All-in (λ S → P (S , b)) (ending b Ss)
  all-ending b     []                 _        = tt
  all-ending true  ((S , true)  ∷ Ss) (p , ps) = p , all-ending true Ss ps
  all-ending true  ((S , false) ∷ Ss) (p , ps) = all-ending true Ss ps
  all-ending false ((S , true)  ∷ Ss) (p , ps) = all-ending false Ss ps
  all-ending false ((S , false) ∷ Ss) (p , ps) = p , all-ending false Ss ps

  apart-ending : (b : Bool) (Ss : List (Val (suc n))) → Apart Ss → Apart (ending b Ss)
  apart-ending b     []                 _        = tt
  apart-ending true  ((S , true)  ∷ Ss) (d , ds) = each-with _ (λ T f e → f (pair e refl)) (all-ending true Ss d) , apart-ending true Ss ds
  apart-ending true  ((S , false) ∷ Ss) (d , ds) = apart-ending true Ss ds
  apart-ending false ((S , true)  ∷ Ss) (d , ds) = apart-ending false Ss ds
  apart-ending false ((S , false) ∷ Ss) (d , ds) = each-with _ (λ T f e → f (pair e refl)) (all-ending false Ss d) , apart-ending false Ss ds

  empty-if : {P : A → Set} (as : List A) → ((a : A) → P a → ⊥) → All-in P as → (k : Nat) → size as ≤ k
  empty-if []       f _       k = tt
  empty-if (a ∷ as) f (p , _) k = ⊥-elim (f a p)

  down : {a b : Nat} → suc a ≡ suc b → a ≡ b
  down = cong λ { zero → zero ; (suc a) → a }

  no-suc : {a : Nat} → suc a ≡ 0 → ⊥
  no-suc ()

  joined : (Ss : List (Val (suc n))) (a b : Nat) → size (ending true Ss) ≤ a → size (ending false Ss) ≤ b → size Ss ≤ a + b
  joined Ss a b p q = subst (_≤ a + b) (sym (in-two Ss)) (+-mono (size (ending true Ss)) a (size (ending false Ss)) b p q)

  Of-size : Val n → Nat → Val n → Set
  Of-size h k S = (many S ≡ k) × Within S h

at-most-choices : (h : Val n) (k : Nat) (Ss : List (Val n)) → Apart Ss → All-in (Of-size h k) Ss → size Ss ≤ among (many h) k
at-most-choices {zero}  _       zero    []            _       _            = tt
at-most-choices {zero}  _       zero    (_ ∷ [])      _       _            = tt
at-most-choices {zero}  _       zero    (_ ∷ _ ∷ _)   (d , _) _            = ⊥-elim (fst d refl)
at-most-choices {zero}  _       (suc k) []            _       _            = tt
at-most-choices {zero}  _       (suc k) (_ ∷ _)       _       ((() , _) , _)
at-most-choices {suc n} (h , false) k Ss d a = joined Ss 0 (among (many h) k) (empty-if _ (λ S p → no (sym (snd (snd p) refl))) (all-ending true Ss a) 0)
  (at-most-choices h k (ending false Ss) (apart-ending false Ss d) (each-with _ (λ S p → fst p , fst (snd p)) (all-ending false Ss a)))
at-most-choices {suc n} (h , true) zero Ss d a = joined Ss 0 1 (empty-if _ (λ S p → no-suc (fst p)) (all-ending true Ss a) 0)
  (subst (size (ending false Ss) ≤_) (one (many h)) (at-most-choices h 0 (ending false Ss) (apart-ending false Ss d) (each-with _ (λ S p → fst p , fst (snd p)) (all-ending false Ss a))))
  where
  one : (m : Nat) → among m 0 ≡ 1
  one zero    = refl
  one (suc m) = refl
at-most-choices {suc n} (h , true) (suc k) Ss d a = joined Ss (among (many h) k) (among (many h) (suc k))
  (at-most-choices h k       (ending true Ss)  (apart-ending true Ss d)  (each-with _ (λ S p → down (fst p) , fst (snd p)) (all-ending true Ss a)))
  (at-most-choices h (suc k) (ending false Ss) (apart-ending false Ss d) (each-with _ (λ S p → fst p , fst (snd p)) (all-ending false Ss a)))

private
  -- of k + 1, and with this occurrence
  Through : Var n → Val n → Nat → Val n → Set
  Through {n} i h k S = (look n S i ≡ true) × Of-size h (suc k) S

  nobody-in : {m : Nat} → 1 ≤ m → m ≡ 0 → ⊥
  nobody-in {zero}  ()
  nobody-in {suc m} _ ()

with-pivot : (i : Var n) (h : Val n) (k : Nat) (Ss : List (Val n)) → Apart Ss → All-in (Through i h k) Ss → size Ss ≤ among (one-less (many h)) k
with-pivot {suc n} (inl _) (h , false) k Ss d a = empty-if Ss (λ S p → no (sym (snd (snd (snd p)) (fst p)))) a _
with-pivot {suc n} (inl _) (h , true)  k Ss d a = subst (size Ss ≤_) (zero-more (among (many h) k)) (joined Ss (among (many h) k) 0
  (at-most-choices h k (ending true Ss) (apart-ending true Ss d) (each-with _ (λ S p → down (fst (snd p)) , fst (snd (snd p))) (all-ending true Ss a)))
  (empty-if _ (λ S p → no (sym (fst p))) (all-ending false Ss a) 0))
  where
  zero-more : (a : Nat) → a + 0 ≡ a
  zero-more zero    = refl
  zero-more (suc a) = cong suc (zero-more a)
with-pivot {suc n} (inr i) (h , false) k Ss d a = joined Ss 0 _ (empty-if _ (λ S p → no (sym (snd (snd (snd p)) refl))) (all-ending true Ss a) 0)
  (with-pivot i h k (ending false Ss) (apart-ending false Ss d) (each-with _ (λ S p → fst p , fst (snd p) , fst (snd (snd p))) (all-ending false Ss a)))
with-pivot {suc n} (inr i) (h , true)  k Ss d a = by (many h) refl k a
  where
  older : (k : Nat) → All-in (Through (inr i) (h , true) k) Ss → size (ending false Ss) ≤ among (one-less (many h)) k
  older k a = with-pivot i h k (ending false Ss) (apart-ending false Ss d) (each-with _ (λ S p → fst p , fst (snd p) , fst (snd (snd p))) (all-ending false Ss a))
  by : (m : Nat) → many h ≡ m → (k : Nat) → All-in (Through (inr i) (h , true) k) Ss → size Ss ≤ among m k
  by zero    e k       a = empty-if Ss (λ S p → nobody-in (someone h i (within-at (fst S) h (fst (snd (snd p))) i (fst p))) e) a _
  by (suc m) e zero    a = joined Ss 0 1 (empty-if _ (λ S p → nobody-in (someone S i (fst p)) (down (fst (snd p)))) (all-ending true Ss a) 0)
    (≤-trans (size (ending false Ss)) (among (one-less (many h)) 0) 1 (older 0 a) (one (one-less (many h))))
    where
    one : (m : Nat) → among m 0 ≤ 1
    one zero    = tt
    one (suc m) = tt
  by (suc m) e (suc k) a = joined Ss (among m k) (among m (suc k))
    (subst (λ q → size (ending true Ss) ≤ among (one-less q) k) e (with-pivot i h k (ending true Ss) (apart-ending true Ss d) (each-with _ (λ S p → fst p , down (fst (snd p)) , fst (snd (snd p))) (all-ending true Ss a))))
    (subst (λ q → size (ending false Ss) ≤ among (one-less q) (suc k)) e (older (suc k) a))
