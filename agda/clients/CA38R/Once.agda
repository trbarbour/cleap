{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R, the unique direct payments. CA38G proves for one direct count that no two of its solves are for the same choice of blocks. Here several
-- regions share a budget, and the same holds for all of them together (`no-two-alike`), for any blocks, ledger, limits, cap and budget.
--
-- * No block is in two regions, and none is in one region twice (`in-one-region`).
-- * So what a choice says about the places of a region says something about blocks of the family (`taken`). Two choices of one region differ in a place, and
--   then in a block. Each choice has a block of its own region, and so two choices of two regions differ as well.
--
-- This is about direct counting alone. What the client has paid before can be paid again: see `Controls.paid-again`.
module CA38R.Once where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-comm ; +-assoc ; ≤-trans ; ≤-more ; ≤-same)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA34H.Cliques using (names)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions ; regions-of ; grow ; from-all ; beside ; with-own ; Grown ; grown ; limits-in ; plus)
open import CA37G.Packed using (paid ; started ; turn)
open import CA37R.Parts
open import CA38G.Labels using (at ; Differ ; only-one ; at-only ; made ; same-number?) renaming (Choice to Places)
open import CA38G.OfBlocks using (paid-log ; paid-once ; paid-chosen ; turns-pay ; entries ; pays ; named ; named-single ; own-of ; set-of ; Two ; one ; one-in ; has-one ; All-differ)

private variable
  j n m : Nat

------------------------------------------------------------------------
-- 1. Each block is in one region

private
  is-it : Var n → Var n → Bool
  is-it {suc n} (inl _) (inl _) = true
  is-it {suc n} (inl _) (inr _) = false
  is-it {suc n} (inr _) (inl _) = false
  is-it {suc n} (inr x) (inr y) = is-it x y

  itself : (x : Var n) → is-it x x ≡ true
  itself {suc n} (inl _) = refl
  itself {suc n} (inr x) = itself x

  one-if : Bool → Nat
  one-if b = choose b 1 0

-- How often a block is in a list, and in all lists together
times : Var n → List (Var n) → Nat
times x []      = 0
times x (m ∷ g) = one-if (is-it x m) + times x g

times-in : Var n → List (List (Var n)) → Nat
times-in x []       = 0
times-in x (g ∷ gs) = times x g + times-in x gs

private
  times-++ : (x : Var n) (g h : List (Var n)) → times x (g ++ h) ≡ times x g + times x h
  times-++ x []      h = refl
  times-++ x (m ∷ g) h = trans (cong (one-if (is-it x m) +_) (times-++ x g h)) (sym (+-assoc (one-if (is-it x m)) (times x g) (times x h)))

  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  module _ (t : Ledger n) (x : Var n) where
    beside-has : (g : List (Var n)) (b : Bool) (r : Grown n) → times-in x (with-own (beside g b r)) ≡ times x g + times-in x (with-own r)
    beside-has g true  (grown h hs) = swapped (times x h) (times x g) (times-in x hs)
    beside-has g false (grown h hs) = trans (cong (_+ times-in x hs) (trans (times-++ x h g) (+-comm (times x h) (times x g)))) (+-assoc (times x g) (times x h) (times-in x hs))

    grow-has : (i : Var n) (gs : List (List (Var n))) → times-in x (with-own (grow t i gs)) ≡ one-if (is-it x i) + times-in x gs
    grow-has i []       = +-assoc (one-if (is-it x i)) 0 0
    grow-has i (g ∷ gs) = trans (beside-has g (from-all t i g) (grow t i gs)) (trans (cong (times x g +_) (grow-has i gs)) (swapped (times x g) (one-if (is-it x i)) (times-in x gs)))

    as-before : (ms : List (Var n)) → times-in x (regions-of t ms) ≡ times x ms
    as-before []       = refl
    as-before (i ∷ ms) = trans (grow-has i (regions-of t ms)) (cong (one-if (is-it x i) +_) (as-before ms))

  older : (x : Var n) (F : Family (Var n) m) → times {suc n} (inr x) (names (each inr F)) ≡ times x (names F)
  older {m = zero}  x _       = refl
  older {m = suc m} x (F , y) = cong (one-if (is-it x y) +_) (older x F)

  newest : (F : Family (Var n) m) → times {suc n} (inl tt) (names (each inr F)) ≡ 0
  newest {m = zero}  _       = refl
  newest {m = suc m} (F , y) = newest F

  once : (x : Var n) → times x (names (everyone n)) ≡ 1
  once {suc n} (inl _) = cong suc (newest (everyone n))
  once {suc n} (inr x) = trans (older x (everyone n)) (once x)

-- This holds for any ledger.
in-one-region : (t : Ledger n) (x : Var n) → times-in x (regions t) ≡ 1
in-one-region {n} t x = trans (as-before t x (names (everyone n))) (once x)

------------------------------------------------------------------------
-- 2. The blocks of a choice

-- The first one of a region is its newest block, and that has the last place.
taken : List (Var n) → Places → Var n → Bool
taken []       p x = false
taken (m ∷ ms) p x = choose (is-it x m) (at (size ms) p) (taken ms p x)

-- Some block is in one of them and not in the other.
Unlike : (P Q : Var n → Bool) → Set
Unlike {n} P Q = Σ (Var n) λ x → ((P x ≡ true) × (Q x ≡ false)) ⊎ ((P x ≡ false) × (Q x ≡ true))

private
  none-taken : (g : List (Var n)) (p : Places) (x : Var n) → times x g ≡ 0 → taken g p x ≡ false
  none-taken []       p x e = refl
  none-taken (m ∷ ms) p x e = by (is-it x m) e
    where
    by : (b : Bool) → one-if b + times x ms ≡ 0 → choose b (at (size ms) p) (taken ms p x) ≡ false
    by false e = none-taken ms p x e

  below-zero : (a : Nat) → a ≤ 0 → a ≡ 0
  below-zero zero _ = refl

  lesser : (k m : Nat) → suc k ≤ suc m → (k ≡ m) ⊎ (suc k ≤ m)
  lesser zero    zero    _ = inl refl
  lesser zero    (suc m) _ = inr tt
  lesser (suc k) (suc m) l = by (lesser k m l)
    where
    by : (k ≡ m) ⊎ (suc k ≤ m) → (suc k ≡ suc m) ⊎ (suc (suc k) ≤ suc m)
    by (inl e) = inl (cong suc e)
    by (inr l) = inr l

  -- The block at a place
  record Placed (g : List (Var n)) (k : Nat) : Set where
    field
      who   : Var n
      there : 1 ≤ times who g
      says  : times who g ≤ 1 → (p : Places) → taken g p who ≡ at k p
  open Placed

  place : (g : List (Var n)) (k : Nat) → suc k ≤ size g → Placed g k
  place (m ∷ ms) k l = by (lesser k (size ms) l)
    where
    by : (k ≡ size ms) ⊎ (suc k ≤ size ms) → Placed (m ∷ ms) k
    by (inl refl) = record { who = m ; there = subst (λ b → 1 ≤ one-if b + times m ms) (sym (itself m)) tt
                           ; says = λ _ p → cong (λ b → choose b (at (size ms) p) (taken ms p m)) (itself m) }
    by (inr l) = record { who = x ; there = ≤-trans 1 (times x ms) (one-if (is-it x m) + times x ms) (there P) (subst (times x ms ≤_) (+-comm (times x ms) (one-if (is-it x m))) (≤-more (times x ms) (one-if (is-it x m))))
                        ; says = λ o p → on (is-it x m) o p }
      where
      P = place ms k l
      x = who P
      on : (b : Bool) → one-if b + times x ms ≤ 1 → (p : Places) → choose b (at (size ms) p) (taken ms p x) ≡ at k p
      on true  o p = ⊥-elim (≤-trans 1 (times x ms) 0 (there P) o)
      on false o p = says P o p

------------------------------------------------------------------------
-- 3. What all regions pay for

-- A region and an entry of CA38G's log
Entry : Set
Entry = Places × Nat

Payment : Nat → Set
Payment n = List (Var n) × Entry

for-blocks : Payment n → Var n → Bool
for-blocks (g , e) = taken g (fst e)

Pairwise : {A : Set} → (A → A → Set) → List A → Set
Pairwise R []       = ⊤
Pairwise R (x ∷ xs) = ((y : _) → y ∈ xs → R x y) × Pairwise R xs

No-two-alike : List (Payment n) → Set
No-two-alike = Pairwise λ x y → Unlike (for-blocks x) (for-blocks y)

private
  with-region : List (Var n) → List (Entry) → List (Payment n)
  with-region g []       = []
  with-region g (e ∷ es) = (g , e) ∷ with-region g es

  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

  same-size : (g : List (Var n)) (es : List (Entry)) → size (with-region g es) ≡ size es
  same-size g []       = refl
  same-size g (e ∷ es) = cong suc (same-size g es)

  from-region : (g : List (Var n)) (es : List (Entry)) (x : Payment n) → x ∈ with-region g es → (fst x ≡ g) × (snd x ∈ es)
  from-region g (e ∷ es) x (inl refl) = refl , inl refl
  from-region g (e ∷ es) x (inr i)    = fst (from-region g es x i) , inr (snd (from-region g es x i))

  in-either : {A : Set} (xs ys : List A) (x : A) → x ∈ (xs ++ ys) → (x ∈ xs) ⊎ (x ∈ ys)
  in-either []       ys x i       = inr i
  in-either (z ∷ xs) ys x (inl e) = inl (inl e)
  in-either (z ∷ xs) ys x (inr i) = by (in-either xs ys x i)
    where
    by : (x ∈ xs) ⊎ (x ∈ ys) → (x ∈ (z ∷ xs)) ⊎ (x ∈ ys)
    by (inl i) = inl (inr i)
    by (inr i) = inr i

  both-lists : {A : Set} {R : A → A → Set} (xs ys : List A) → Pairwise R xs → Pairwise R ys → ((x y : A) → x ∈ xs → y ∈ ys → R x y) → Pairwise R (xs ++ ys)
  both-lists []       ys _       Q f = Q
  both-lists {R = R} (x ∷ xs) ys (h , P) Q f = (λ y i → by y (in-either xs ys y i)) , both-lists xs ys P Q (λ x y i k → f x y (inr i) k)
    where
    by : (y : _) → (y ∈ xs) ⊎ (y ∈ ys) → R x y
    by y (inl i) = h y i
    by y (inr i) = f x y (inl refl) i

module _ {j n : Nat} (as : Family (Block j) n) where

  -- The first entries of each region's own log. CA38G's log doesn't ask for limits.
  all-logs : List (List (Var n)) → List Nat → List (Payment n)
  all-logs (g ∷ gs) (e ∷ es) = with-region g (paid-log (blocks-of as g) e) ++ all-logs gs es
  all-logs _        _        = []

  private
    true-false : {b : Bool} → b ≡ true → b ≡ false → ⊥
    true-false refl ()

    -- A choice says nothing about a place that the region doesn't have.
    has-place : (g : List (Var n)) (e : Nat) (x : Entry) → x ∈ paid-log (blocks-of as g) e → (k : Nat) → at k (fst x) ≡ true → suc k ≤ size g
    has-place g e x i k a = by (suc k ≤ᵇ size g) (tested (suc k) (size g))
      where
      C = paid-chosen (blocks-of as g) e x i
      not-so : size g ≤ k → (m : _) → m ∈ named (blocks-of as g) → at k (set-of m) ≡ false
      not-so l m q = trans (cong (λ t → at k (made t)) (snd S)) (only-one k (own-of m) other)
        where
        S = named-single (blocks-of as g) m q
        never : (a : Nat) → suc a ≤ a → ⊥
        never (suc a) l = never a l
        other : k ≡ own-of m → ⊥
        other refl = never k (≤-trans (suc k) (size g) k (fst S) l)
      by : (b : Bool) → Means (suc k) (size g) b → suc k ≤ size g
      by true  l = l
      by false l = ⊥-elim (true-false a (snd C k (not-so l)))

    -- Each choice has a place, and so a block.
    some-block : (g : List (Var n)) (e : Nat) (x : Entry) → x ∈ paid-log (blocks-of as g) e → ((y : Var n) → times y g ≤ 1) → Σ (Var n) λ y → (1 ≤ times y g) × (taken g (fst x) y ≡ true)
    some-block g e x i o = who P , there P , trans (says P (o (who P)) (fst x)) (has-one T k (trans (cong (λ t → at k (made t)) (snd S)) (at-only k)))
      where
      T = fst (paid-chosen (blocks-of as g) e x i)
      S = named-single (blocks-of as g) (one T) (one-in T)
      k = own-of (one T)
      P = place g k (fst S)

    in-region : (g : List (Var n)) (e : Nat) → ((y : Var n) → times y g ≤ 1) → No-two-alike (with-region g (paid-log (blocks-of as g) e))
    in-region g e o = go (paid-log (blocks-of as g) e) (λ _ i → i) (paid-once (blocks-of as g) e)
      where
      at-a-block : (x y : Entry) → x ∈ paid-log (blocks-of as g) e → y ∈ paid-log (blocks-of as g) e → Differ (fst x) (fst y) → Unlike (taken g (fst x)) (taken g (fst y))
      at-a-block x y i k (p , inl (a , b)) = who P , inl (trans (says P (o (who P)) (fst x)) a , trans (says P (o (who P)) (fst y)) b)
        where P = place g p (has-place g e x i p a)
      at-a-block x y i k (p , inr (a , b)) = who P , inr (trans (says P (o (who P)) (fst x)) a , trans (says P (o (who P)) (fst y)) b)
        where P = place g p (has-place g e y k p b)
      go : (es : List (Entry)) → ((x : Entry) → x ∈ es → x ∈ paid-log (blocks-of as g) e) → All-differ {j} es → No-two-alike (with-region g es)
      go []       f _       = tt
      go (x ∷ es) f (h , H) = (λ y i → subst (λ r → Unlike (taken g (fst x)) (taken r (fst (snd y)))) (sym (fst (from-region g es y i)))
                                  (at-a-block x (snd y) (f x (inl refl)) (f (snd y) (inr (snd (from-region g es y i)))) (h (snd y) (snd (from-region g es y i)))))
                            , go es (λ y i → f y (inr i)) H

    -- The region of a later payment has none of the blocks that are in no later region.
    not-in-later : (gs : List (List (Var n))) (es : List Nat) (x : Payment n) → x ∈ all-logs gs es → (y : Var n) → times-in y gs ≡ 0 → for-blocks x y ≡ false
    not-in-later (g ∷ gs) (e ∷ es) x i y z = by (in-either (with-region g (paid-log (blocks-of as g) e)) (all-logs gs es) x i)
      where
      parts-zero : (a b : Nat) → a + b ≡ 0 → (a ≡ 0) × (b ≡ 0)
      parts-zero zero zero _ = refl , refl
      Z = parts-zero (times y g) (times-in y gs) z
      by : (x ∈ with-region g (paid-log (blocks-of as g) e)) ⊎ (x ∈ all-logs gs es) → for-blocks x y ≡ false
      by (inl i) = trans (cong (λ r → taken r (fst (snd x)) y) (fst (from-region g _ x i))) (none-taken g (fst (snd x)) y (fst Z))
      by (inr i) = not-in-later gs es x i y (snd Z)

  -- No block is in two of these lists, or in one of them twice.
  logs-unlike : (gs : List (List (Var n))) → ((y : Var n) → times-in y gs ≤ 1) → (es : List Nat) → No-two-alike (all-logs gs es)
  logs-unlike []       o []       = tt
  logs-unlike []       o (_ ∷ _)  = tt
  logs-unlike (g ∷ gs) o []       = tt
  logs-unlike (g ∷ gs) o (e ∷ es) = both-lists (with-region g (paid-log (blocks-of as g) e)) (all-logs gs es) (in-region g e here) (logs-unlike gs rest es) apart
    where
    here : (y : Var n) → times y g ≤ 1
    here y = ≤-trans (times y g) (times y g + times-in y gs) 1 (≤-more (times y g) (times-in y gs)) (o y)
    rest : (y : Var n) → times-in y gs ≤ 1
    rest y = ≤-trans (times-in y gs) (times y g + times-in y gs) 1 (subst (times-in y gs ≤_) (+-comm (times-in y gs) (times y g)) (≤-more (times-in y gs) (times y g))) (o y)
    none-left : (a b : Nat) → 1 ≤ a → a + b ≤ 1 → b ≡ 0
    none-left (suc zero)    b _ l = below-zero b l
    none-left (suc (suc a)) b _ ()
    apart : (x y : Payment n) → x ∈ with-region g (paid-log (blocks-of as g) e) → y ∈ all-logs gs es → Unlike (for-blocks x) (for-blocks y)
    apart x y i k = fst B , inl (trans (cong (λ r → taken r (fst (snd x)) (fst B)) (fst F)) (snd (snd B)) , not-in-later gs es y k (fst B) (none-left (times (fst B) g) (times-in (fst B) gs) (fst (snd B)) (o (fst B))))
      where
      F = from-region g _ x i
      B = some-block g e (snd x) (snd F) here

  ----------------------------------------------------------------------
  -- 4. The handed over count pays for the first entries of these logs.

  record Each-once (c : Count j) (gs : List (List (Var n))) : Set where
    field
      how-far : List Nat
      for-all : paid-in-all (parts c) ≡ size (all-logs gs how-far)
      unlike  : No-two-alike (all-logs gs how-far)
  open Each-once public

  private
    plus-equal : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    plus-equal refl refl = refl

    -- `before`: a region that is shut, or that gets nothing, pays nothing.
    Log-of : List (List (Var n)) → List (Part j) → Set
    Log-of gs ps = Σ (List Nat) λ es → paid-in-all ps ≡ size (all-logs gs es)

    with-first : (g : List (Var n)) (gs : List (List (Var n))) (p : Part j) (ps : List (Part j)) (e : Nat) → paid-for p ≡ size (paid-log (blocks-of as g) e) → Log-of gs ps → Log-of (g ∷ gs) (p ∷ ps)
    with-first g gs p ps e q (es , r) = e ∷ es , trans (plus-equal (trans q (sym (same-size g (paid-log (blocks-of as g) e)))) r) (sym (size-++ (with-region g (paid-log (blocks-of as g) e)) (all-logs gs es)))

    module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where
      not-begun : (w b : Limits) (gs : List (List (Var n))) → Log-of gs (opened as w b (each-region which ns t gs))
      not-begun w b []       = [] , refl
      not-begun w b (g ∷ gs) = with-first g gs (open-part as g K′) (opened as w (plus b K) (each-region which ns t gs)) 0 (none (meets K′)) (not-begun w (plus b K) gs)
        where
        K  = limits-in which ns t g
        K′ = left-by w (plus b (sum-of as (each-region which ns t gs))) K
        none : (c : Bool) → paid-for (choose c (shut K′) (going (started (lowest K′) (highest K′) (blocks-of as g)))) ≡ 0
        none true  = refl
        none false = refl

      paying : (a : Nat) (w b : Limits) (gs : List (List (Var n))) → Log-of gs (pay a (opened as w b (each-region which ns t gs)))
      paying a w b []       = [] , refl
      paying a w b (g ∷ gs) = by (meets K′)
        where
        K  = limits-in which ns t g
        K′ = left-by w (plus b (sum-of as (each-region which ns t gs))) K
        later = opened as w (plus b K) (each-region which ns t gs)
        S  = started (lowest K′) (highest K′) (blocks-of as g)
        by : (c : Bool) → Log-of (g ∷ gs) (pay a (choose c (shut K′) (going S) ∷ later))
        by true  = with-first g gs (shut K′) (pay a later) 0 refl (paying a w (plus b K) gs)
        by false = with-first g gs (going (turn a S)) (pay (a - (paid (turn a S) - paid S)) later) (entries L) (pays L) (paying (a - (paid (turn a S) - paid S)) w (plus b K) gs)
          where L = turns-pay (blocks-of as g) (lowest K′) (highest K′) (a ∷ [])

  -- No two of all direct solves are for the same blocks. Any limits may be handed over, and so also those with the cap.
  no-two-alike : (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) (w : Limits) (a : Nat) → Each-once (direct a (begun which as ns t w)) (regions t)
  no-two-alike which ns t w a = record { how-far = fst L ; for-all = snd L ; unlike = logs-unlike (regions t) (λ y → ≤-same (in-one-region t y)) (fst L) }
    where
    c = begun which as ns t w
    by : (b : Bool) → Log-of (regions t) (parts (choose b c (seen (whole c) (pay a (parts c)))))
    by true  = not-begun which ns t w (from-to 0 0) (regions t)
    by false = paying which ns t a w (from-to 0 0) (regions t)
    L = by (meets (whole c))
