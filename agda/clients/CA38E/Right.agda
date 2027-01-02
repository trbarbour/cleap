{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38E, which evidence may be added. CA37E proves by how much the sum with fours falls short of the union: a thing in m members is missed
-- m - 1 choose 4 times. Here:
--
-- * entries for different fives with one member in common, the pivot, add up to no more than that (`pivot-below`, `best-below`): a thing in m
--   members, one of them the pivot, is in m - 1 choose 4 fives with the pivot, and a thing not in the pivot is in none;
-- * so the best pivot may be added to the sum (`with-best`), and it is at least each entry alone (`single-below`);
-- * a book keeps one entry for a set, so the bound holds after each part of a stream, whatever comes twice or in another order
--   (`note-good`, `take-in-good`, `so-far`);
-- * a new number for a set changes a pivot's total by the difference only (`by-the-difference`).
--
-- Totals of different pivots must not be added: see `CA38E.Controls`.
module CA38E.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; choose ; _≤ᵇ_ ; +-mono ; +-comm ; +-zero)
open import CA13H.Language using (Val ; Var ; look ; _⇔_)
open import CA15C.Finite using (Once ; size)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA30E.Grow using (everyone)
open import CA30E.Orders using (at-everyone)
open import CA30R.Ledger using (larger)
open import CA33D.Fourth using () renaming (module General to Fourth)
open import CA34H.Cliques using (names)
open import CA34H.Right using (sum-over)
open import CA35D.Right using (All-in)
open import CA36E.Fifth using () renaming (module General to Fifth)
open import CA37E.Rows using (beyond) renaming (module General to Rows)
open import CA37F.Right using (Differ)
open import CA38E.Evidence
open import CA38E.Subsets

private variable
  B : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Numbers and keys

private
  no : true ≡ false → ⊥
  no ()

  choosing : (P : B → Set) (b : Bool) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  choosing P true  f g = f refl
  choosing P false f g = g refl

  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  below-is : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  below-is zero    b       _ = tt
  below-is (suc a) zero    ()
  below-is (suc a) (suc b) e = below-is a b e

  above-is : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
  above-is zero    b       ()
  above-is (suc a) zero    _ = tt
  above-is (suc a) (suc b) e = above-is a b e

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = choosing (a ≤_) (a ≤ᵇ b) (below-is a b) (λ _ → ≤-refl a)

  larger-right : (a b : Nat) → b ≤ larger a b
  larger-right a b = choosing (b ≤_) (a ≤ᵇ b) (λ _ → ≤-refl b) (above-is a b)

  first-part : (a b : Nat) → a ≤ a + b
  first-part zero    b = tt
  first-part (suc a) b = first-part a b

  second-part : (a b : Nat) → b ≤ a + b
  second-part a b = subst (b ≤_) (+-comm b a) (first-part b a)

  by-more : (a b : Nat) → larger a b ≡ a + (b - a)
  by-more zero    b       = refl
  by-more (suc a) zero    = cong suc (sym (+-zero a))
  by-more (suc a) (suc b) = choosing (λ q → q ≡ suc a + (b - a)) (a ≤ᵇ b)
    (λ e → cong suc (trans (sym (cong (λ c → choose c b a) e)) (by-more a b)))
    (λ e → cong suc (trans (sym (cong (λ c → choose c b a) e)) (by-more a b)))

equal-is : (S T : Val n) → equal S T ≡ true → S ≡ T
equal-is {zero}  _           _           _ = refl
equal-is {suc n} (S , true)  (T , true)  e = cong (_, true) (equal-is S T e)
equal-is {suc n} (S , false) (T , false) e = cong (_, false) (equal-is S T e)
equal-is {suc n} (S , true)  (T , false) ()
equal-is {suc n} (S , false) (T , true)  ()

equal-itself : (S : Val n) → equal S S ≡ true
equal-itself {zero}  _           = refl
equal-itself {suc n} (S , true)  = equal-itself S
equal-itself {suc n} (S , false) = equal-itself S

keys : Book n → List (Val n)
keys []            = []
keys ((S , _) ∷ b) = S ∷ keys b

-- What entries say, for any meaning that larger numbers keep
module _ (P : Entry n → Set) where

  note-keeps : ((S : Val n) (e f : Nat) → P (S , e) → P (S , f) → P (S , larger e f)) → (x : Entry n) (b : Book n) → P x → All-in P b → All-in P (note x b)
  note-keeps join x       []            p _        = p , tt
  note-keeps join (S , e) ((T , f) ∷ b) p (q , qs) = choosing (All-in P) (equal S T)
    (λ h → join T f e q (subst (λ S → P (S , e)) (equal-is S T h) p) , qs) (λ _ → q , note-keeps join (S , e) b p qs)

private
  -- A note adds no key but its own.
  new-key : {P : Val n → Set} (S : Val n) (e : Nat) (b : Book n) → P S → All-in P (keys b) → All-in P (keys (note (S , e) b))
  new-key S e []            p _        = p , tt
  new-key {P = P} S e ((T , f) ∷ b) p (q , qs) = choosing (λ b → All-in P (keys b)) (equal S T) (λ _ → q , qs) (λ _ → q , new-key S e b p qs)

note-apart : (x : Entry n) (b : Book n) → Apart (keys b) → Apart (keys (note x b))
note-apart x       []            _        = tt , tt
note-apart (S , e) ((T , f) ∷ b) (d , ds) = choosing (λ b → Apart (keys b)) (equal S T) (λ _ → d , ds)
  (λ h → new-key S e b (λ q → no (trans (sym (equal-itself S)) (trans (cong (equal S) (sym q)) h))) d , note-apart (S , e) b ds)

------------------------------------------------------------------------
-- 2. A set that is known already

-- The pivot's part of the difference
gain : Var n → Entry n → Book n → Nat
gain {n} i (S , e) b = choose (look n S i) (e - said S b) 0

by-the-difference : (i : Var n) (x : Entry n) (b : Book n) → pivot i (note x b) ≡ pivot i b + gain i x b
by-the-difference {n} i (S , e) [] = by (look n S i)
  where
  by : (c : Bool) → total (choose c ((S , e) ∷ []) []) ≡ choose c (e - 0) 0
  by true  = +-zero e
  by false = refl
by-the-difference {n} i (S , e) ((T , f) ∷ b) = by (equal S T) refl
  where
  more : (a : Nat) → pivot i ((T , a) ∷ b) ≡ choose (look n T i) a 0 + pivot i b
  more a = at-bit (look n T i)
    where
    at-bit : (c : Bool) → total (choose c ((T , a) ∷ through i b) (through i b)) ≡ choose c a 0 + total (through i b)
    at-bit true  = refl
    at-bit false = refl
  later : (a : Nat) (r : Book n) → pivot i ((T , a) ∷ r) ≡ choose (look n T i) a 0 + pivot i r
  later a r = at-bit (look n T i)
    where
    at-bit : (c : Bool) → total (choose c ((T , a) ∷ through i r) (through i r)) ≡ choose c a 0 + total (through i r)
    at-bit true  = refl
    at-bit false = refl
  grown : (c : Bool) (r : Nat) → choose c (larger f e) 0 + r ≡ (choose c f 0 + r) + choose c (e - f) 0
  grown true  r = trans (cong (_+ r) (by-more f e)) (arrange (f ∷ (e - f) ∷ r ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) ((# 0 ⊕ # 2) ⊕ # 1) refl)
  grown false r = sym (+-zero r)
  by : (c : Bool) → equal S T ≡ c →
       pivot i (choose c ((T , larger f e) ∷ b) ((T , f) ∷ note (S , e) b)) ≡ pivot i ((T , f) ∷ b) + choose (look n S i) (e - choose c f (said S b)) 0
  by true  h = trans (more (larger f e)) (trans (grown (look n T i) (pivot i b))
    (both (sym (more f)) (cong (λ S → choose (look n S i) (e - f) 0) (sym (equal-is S T h)))))
  by false h = trans (later f (note (S , e) b)) (trans (cong (choose (look n T i) f 0 +_) (by-the-difference i (S , e) b))
    (trans (arrange (choose (look n T i) f 0 ∷ pivot i b ∷ gain i (S , e) b ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) ((# 0 ⊕ # 1) ⊕ # 2) refl) (cong (_+ gain i (S , e) b) (sym (more f)))))

-- The same again, or less, changes no total.
nothing-new : (i : Var n) (S : Val n) (e : Nat) (b : Book n) → e ≤ said S b → pivot i (note (S , e) b) ≡ pivot i b
nothing-new {n} i S e b h = trans (by-the-difference i (S , e) b) (trans (cong (pivot i b +_) (by (look n S i))) (+-zero _))
  where
  no-rest : (a b : Nat) → a ≤ b → a - b ≡ 0
  no-rest zero    zero    _ = refl
  no-rest zero    (suc b) _ = refl
  no-rest (suc a) zero    ()
  no-rest (suc a) (suc b) h = no-rest a b h
  by : (c : Bool) → choose c (e - said S b) 0 ≡ 0
  by true  = no-rest e (said S b) h
  by false = refl

never-less : (i : Var n) (x : Entry n) (b : Book n) → pivot i b ≤ pivot i (note x b)
never-less i x b = subst (pivot i b ≤_) (sym (by-the-difference i x b)) (first-part (pivot i b) (gain i x b))

------------------------------------------------------------------------
-- 3. The best pivot and single entries

private
  at-most : (f : Var n → Nat) (is : List (Var n)) (u : Nat) → ((i : Var n) → f i ≤ u) → greatest f is ≤ u
  at-most f []       u h = tt
  at-most f (i ∷ is) u h = choosing (_≤ u) (f i ≤ᵇ greatest f is) (λ _ → at-most f is u h) (λ _ → h i)

  one-of-them : (f : Var n → Nat) (is : List (Var n)) (i : Var n) → i ∈ is → f i ≤ greatest f is
  one-of-them f (i ∷ is) j (inl e) = subst (λ j → f j ≤ greatest f (i ∷ is)) e (larger-left (f i) (greatest f is))
  one-of-them f (i ∷ is) j (inr m) = ≤-trans (f j) (greatest f is) (greatest f (i ∷ is)) (one-of-them f is j m) (larger-right (f i) (greatest f is))

  named : (xs : Family B n) (i : Var n) → at xs i ∈ names xs
  named {n = suc n} (xs , x) (inl _) = inl refl
  named {n = suc n} (xs , x) (inr i) = inr (named xs i)

  -- Somebody is in a set that isn't empty.
  member : (S : Val n) {k : Nat} → many S ≡ suc k → Σ (Var n) λ i → look n S i ≡ true
  member {zero}  _           ()
  member {suc n} (S , true)  e = inl tt , refl
  member {suc n} (S , false) e = let i , p = member S e in inr i , p

  entry-below : (i : Var n) (S : Val n) (e : Nat) (b : Book n) → (S , e) ∈ b → look n S i ≡ true → e ≤ pivot i b
  entry-below {n} i S e ((T , f) ∷ b) (inl q) p = choosing (λ b → e ≤ total b) (look n T i) {(T , f) ∷ through i b} {through i b}
    (λ _ → subst (λ x → snd x ≤ f + pivot i b) q (first-part f (pivot i b)))
    (λ r → ⊥-elim (no (trans (sym p) (trans (cong (λ x → look n (fst x) i) (sym q)) r))))
  entry-below {n} i S e ((T , f) ∷ b) (inr m) p = choosing (λ b → e ≤ total b) (look n T i) {(T , f) ∷ through i b} {through i b}
    (λ _ → ≤-trans e (pivot i b) (f + pivot i b) (entry-below i S e b m p) (second-part f (pivot i b))) (λ _ → entry-below i S e b m p)

each-pivot : (b : Book n) (i : Var n) → pivot i b ≤ best b
each-pivot {n} b i = one-of-them (λ i → pivot i b) (names (everyone n)) i (subst (_∈ names (everyone n)) (at-everyone n i) (named (everyone n) i))

-- Each entry alone is at most the best pivot, since its members are pivots too.
entry-to-best : (S : Val n) (e : Nat) (b : Book n) {k : Nat} → many S ≡ suc k → (S , e) ∈ b → e ≤ best b
entry-to-best S e b some m = let i , p = member S some in ≤-trans e (pivot i b) (best b) (entry-below i S e b m p) (each-pivot b i)

private
  one-at : {C : Set} {P : C → Set} (as : List C) → All-in P as → (a : C) → a ∈ as → P a
  one-at {P = P} (a ∷ as) (p , ps) b (inl e) = subst P e p
  one-at         (a ∷ as) (p , ps) b (inr m) = one-at as ps b m

  largest-below : (b : Book n) (u : Nat) → ((S : Val n) (e : Nat) → (S , e) ∈ b → e ≤ u) → single b ≤ u
  largest-below []            u h = tt
  largest-below ((S , e) ∷ b) u h = choosing (_≤ u) (e ≤ᵇ single b) (λ _ → largest-below b u (λ T f m → h T f (inr m))) (λ _ → h S e (inl refl))

single-below : (b : Book n) → All-in (λ x → many (fst x) ≡ 5) b → single b ≤ best b
single-below b h = largest-below b (best b) (λ S e m → entry-to-best S e b (one-at b h (S , e) m) m)

------------------------------------------------------------------------

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Fourth d Shows listed meet meet-exact number number-right using (triples)
  open Fifth d Shows listed meet meet-exact number number-right using (fours)
  open Rows d Shows listed meet meet-exact number number-right using (shown? ; Shown ; holds ; times ; missed ; excess ; number-over)

  ----------------------------------------------------------------------
  -- 4. What a certificate is

  Members-show : Family X n → Val n → A → Set
  Members-show {n} xs S v = (i : Var n) → look n S i ≡ true → Shows (at xs i) v

  -- Five members, and something with at least so many things, all of them in the five
  Certified : Family X n → Entry n → Set
  Certified xs (S , e) = (many S ≡ 5) × Σ X λ z → ((v : A) → Shows z v → Members-show xs S v) × (e ≤ number z)

  -- One entry for a set, and each is right
  Good : Family X n → Book n → Set
  Good xs b = Apart (keys b) × All-in (Certified xs) b

  -- From five different members in any order
  certified : (xs : Family X n) (is : List (Var n)) → size is ≡ 5 → Differ is → (z : X) → ((v : A) → Shows z v → All-in (λ i → Shows (at xs i) v) is) →
              (e : Nat) → e ≤ number z → Certified xs (set-of is , e)
  certified xs is five-of-them different z h e below = trans (as-many is different) five-of-them , z , (λ v s i p → set-in-list is (h v s) i p) , below

  -- Nothing known is always right.
  unknown : (xs : Family X n) (S : Val n) → many S ≡ 5 → (z : X) → ((v : A) → Shows z v → Members-show xs S v) → Certified xs (S , 0)
  unknown xs S h z f = h , z , f , tt

  note-good : (xs : Family X n) (x : Entry n) (b : Book n) → Certified xs x → Good xs b → Good xs (note x b)
  note-good xs x b c (apart , right) = note-apart x b apart , note-keeps (Certified xs) either x b c right
    where
    either : (S : Val _) (e f : Nat) → Certified xs (S , e) → Certified xs (S , f) → Certified xs (S , larger e f)
    either S e f p q = choosing (λ g → Certified xs (S , g)) (e ≤ᵇ f) (λ _ → q) (λ _ → p)

  take-in-good : (xs : Family X n) (es : List (Entry n)) (b : Book n) → All-in (Certified xs) es → Good xs b → Good xs (take-in es b)
  take-in-good xs []       b _        g = g
  take-in-good xs (e ∷ es) b (c , cs) g = take-in-good xs es (note e b) cs (note-good xs e b c g)

  ----------------------------------------------------------------------
  -- 5. Who shows a thing

  private
    yes-one : (x : X) (v : A) → Shows x v → holds x v ≡ 1
    yes-one x v s with shown? x v
    ... | inl _ = refl
    ... | inr k = ⊥-elim (k s)

    no-one : (x : X) (v : A) → (Shows x v → ⊥) → holds x v ≡ 0
    no-one x v k with shown? x v
    ... | inl s = ⊥-elim (k s)
    ... | inr _ = refl

    yes? : {x : X} {v : A} → Shown x v → Bool
    yes? (inl _) = true
    yes? (inr _) = false

  who : Family X n → A → Val n
  who {zero}  _        v = tt
  who {suc n} (xs , x) v = who xs v , yes? (shown? x v)

  who-many : (xs : Family X n) (v : A) → many (who xs v) ≡ times xs v
  who-many {zero}  _        v = refl
  who-many {suc n} (xs , x) v = trans (+-comm (bit (yes? (shown? x v))) (many (who xs v))) (both (who-many xs v) (by (shown? x v)))
    where
    by : (s : Shown x v) → bit (yes? s) ≡ holds x v
    by (inl s) = sym (yes-one x v s)
    by (inr k) = sym (no-one x v k)

  private
    who-shows : (xs : Family X n) (v : A) (i : Var n) → Shows (at xs i) v → look n (who xs v) i ≡ true
    who-shows {suc n} (xs , x) v (inl _) s = by (shown? x v)
      where
      by : (t : Shown x v) → yes? t ≡ true
      by (inl _) = refl
      by (inr k) = ⊥-elim (k s)
    who-shows {suc n} (xs , x) v (inr i) s = who-shows xs v i s

    in-some : (xs : Family X n) (i : Var n) (v : A) → Shows (at xs i) v → Some xs v
    in-some {suc n} (xs , x) (inl _) v s = inr s
    in-some {suc n} (xs , x) (inr i) v s = inl (in-some xs i v s)

  ----------------------------------------------------------------------
  -- 6. One pivot

  private
    sum-below : (us : List A) (f g : A → Nat) → ((a : A) → f a ≤ g a) → sum-over us f ≤ sum-over us g
    sum-below []       f g h = tt
    sum-below (u ∷ us) f g h = +-mono (sum-over us f) (sum-over us g) (f u) (g u) (sum-below us f g h) (h u)

    sum-plus : (us : List A) (f g : A → Nat) → sum-over us (λ a → f a + g a) ≡ sum-over us f + sum-over us g
    sum-plus []       f g = refl
    sum-plus (u ∷ us) f g = trans (cong (_+ (f u + g u)) (sum-plus us f g))
      (arrange (sum-over us f ∷ sum-over us g ∷ f u ∷ g u ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)

    -- In the book for this pivot
    Here : Family X n → Var n → Entry n → Set
    Here {n} xs i x = (look n (fst x) i ≡ true) × Certified xs x

    through-here : (xs : Family X n) (i : Var n) (b : Book n) → All-in (Certified xs) b → All-in (Here xs i) (through i b)
    through-here         xs i []            _        = tt
    through-here {n = n} xs i ((S , e) ∷ b) (c , cs) = choosing (All-in (Here xs i)) (look n S i) (λ p → (p , c) , through-here xs i b cs) (λ _ → through-here xs i b cs)

    keys-through : {P : Val n → Set} (i : Var n) (b : Book n) → All-in P (keys b) → All-in P (keys (through i b))
    keys-through             i []            _        = tt
    keys-through {n} {P = P} i ((S , e) ∷ b) (p , ps) = choosing (λ b → All-in P (keys b)) (look n S i) {(S , e) ∷ through i b} {through i b} (λ _ → p , keys-through i b ps) (λ _ → keys-through i b ps)

    apart-through : (i : Var n) (b : Book n) → Apart (keys b) → Apart (keys (through i b))
    apart-through     i []            _        = tt
    apart-through {n} i ((S , e) ∷ b) (d , ds) = choosing (λ b → Apart (keys b)) (look n S i) {(S , e) ∷ through i b} {through i b} (λ _ → keys-through i b d , apart-through i b ds) (λ _ → apart-through i b ds)

  module _ (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where
    private
      -- The sets whose certificate has this thing
      with-it : (i : Var n) (b : Book n) → All-in (Here xs i) b → A → List (Val n)
      put-if  : (i : Var n) (S : Val n) (b : Book n) → All-in (Here xs i) b → (v : A) (z : X) → Shown z v → List (Val n)
      with-it i []            _                                v = []
      with-it i ((S , e) ∷ b) ((_ , _ , z , _) , cs) v = put-if i S b cs v z (shown? z v)
      put-if i S b cs v z (inl _) = S ∷ with-it i b cs v
      put-if i S b cs v z (inr _) = with-it i b cs v

      some-of : {P : Val n → Set} (i : Var n) (b : Book n) (cs : All-in (Here xs i) b) (v : A) → All-in P (keys b) → All-in P (with-it i b cs v)
      some-of i []            _                       v _        = tt
      some-of i ((S , e) ∷ b) ((_ , _ , z , _) , cs) v (p , ps) with shown? z v
      ... | inl _ = p , some-of i b cs v ps
      ... | inr _ = some-of i b cs v ps

      still-apart : (i : Var n) (b : Book n) (cs : All-in (Here xs i) b) (v : A) → Apart (keys b) → Apart (with-it i b cs v)
      still-apart i []            _                       v _        = tt
      still-apart i ((S , e) ∷ b) ((_ , _ , z , _) , cs) v (d , ds) with shown? z v
      ... | inl _ = some-of i b cs v d , still-apart i b cs v ds
      ... | inr _ = still-apart i b cs v ds

      Fits : Var n → A → Val n → Set
      Fits i v S = (look n S i ≡ true) × ((many S ≡ 5) × Within S (who xs v))

      they-fit : (i : Var n) (b : Book n) (cs : All-in (Here xs i) b) (v : A) → All-in (Fits i v) (with-it i b cs v)
      they-fit i []            _                               v = tt
      they-fit i ((S , e) ∷ b) ((p , five-of-them , z , f , _) , cs) v with shown? z v
      ... | inl s = (p , five-of-them , within-if S (who xs v) (λ j q → who-shows xs v j (f v s j q))) , they-fit i b cs v
      ... | inr _ = they-fit i b cs v

      -- A thing in m members is in m - 1 choose 4 of the sets at most.
      each-thing : (i : Var n) (b : Book n) (cs : All-in (Here xs i) b) → Apart (keys b) → (v : A) → size (with-it i b cs v) ≤ beyond (times xs v)
      each-thing i b cs d v = subst (λ m → size (with-it i b cs v) ≤ beyond m) (who-many xs v)
        (with-pivot i (who xs v) 4 (with-it i b cs v) (still-apart i b cs v d) (they-fit i b cs v))

      by-things : (i : Var n) (b : Book n) (cs : All-in (Here xs i) b) → total b ≤ sum-over us (λ v → size (with-it i b cs v))
      by-things i []            _ = tt
      by-things i ((S , e) ∷ b) ((p , _ , z , f , below) , cs) = ≤-trans (e + total b) (number z + sum-over us rest) (sum-over us (λ v → size (put-if i S b cs v z (shown? z v))))
          (+-mono e (number z) (total b) (sum-over us rest) below (by-things i b cs))
          (subst (_≤ sum-over us (λ v → size (put-if i S b cs v z (shown? z v)))) (trans (sum-plus us (holds z) rest) (cong (_+ sum-over us rest) (sym (number-over us (fst U) z covered))))
            (sum-below us (λ v → holds z v + rest v) (λ v → size (put-if i S b cs v z (shown? z v))) one-place))
        where
        rest : A → Nat
        rest v = size (with-it i b cs v)
        covered : (v : A) → Shows z v → v ∈ us
        covered v s = snd (snd U v) (in-some xs i v (f v s i p))
        one-place : (v : A) → holds z v + rest v ≤ size (put-if i S b cs v z (shown? z v))
        one-place v with shown? z v
        ... | inl _ = ≤-refl (suc (rest v))
        ... | inr _ = ≤-refl (rest v)

    pivot-below : (b : Book n) → Good xs b → (i : Var n) → pivot i b ≤ missed xs us
    pivot-below b (d , cs) i = ≤-trans (pivot i b) (sum-over us (λ v → size (with-it i (through i b) here v))) (missed xs us) (by-things i (through i b) here)
      (sum-below us _ _ (each-thing i (through i b) here (apart-through i b d)))
      where here = through-here xs i b cs

    best-below : (b : Book n) → Good xs b → best b ≤ missed xs us
    best-below b g = at-most (λ i → pivot i b) (names (everyone n)) (missed xs us) (pivot-below b g)

    -- So it may be added to the sum with fours. CA37R's `with-excess-right` takes this as it is.
    with-best : (b : Book n) → Good xs b → (singles xs + triples xs) + best b ≤ (size us + pairs xs) + fours xs
    with-best b g = subst ((singles xs + triples xs) + best b ≤_) (excess xs us U)
      (+-mono (singles xs + triples xs) (singles xs + triples xs) (best b) (missed xs us) (≤-refl (singles xs + triples xs)) (best-below b g))

    -- After any part of a stream of right certificates. What follows starts from the book so far, which is good again (`take-in-good`).
    so-far : (es : List (Entry n)) → All-in (Certified xs) es → (singles xs + triples xs) + best (take-in es []) ≤ (size us + pairs xs) + fours xs
    so-far es cs = with-best (take-in es []) (take-in-good xs es [] cs (tt , tt))
