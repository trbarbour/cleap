{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: CA36A's selection with one table for all candidates. Without one of its exclusions a request
-- wants one more pair at most. So a candidate marks one place in the table of the request. If the pair isn't
-- wanted there either, the table is the same, and the answer is already known.
module CA37A.Select where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA34A.Asked renaming (Said to Answers) using ()
open import CA35B.Depths using (not; later; is-false; not-true)
open import CA35B.Language
open import CA36A.Select
open import CA37A.Hidden using (try)
open import CA37A.Lists
open import CA37A.Table

------------------------------------------------------------------------
-- 1. What runs

-- What a selection says, without its proofs
data Route : Set where
  names : Answers → Route
  guard : (u v : Nat) → Answers → Route
  no-route : Route

-- Mark y = v in the row of the numbers from n down.
mark-row : (n v : Nat) → List Bool → List Bool
mark-row n       v []       = []
mark-row zero    v (c ∷ cs) = if-then (0 == v) true c ∷ cs
mark-row (suc n) v (c ∷ cs) = by (suc n == v)
  where
  by : Bool → List Bool
  by true  = true ∷ cs
  by false = c ∷ mark-row n v cs

-- The row number i, counted from here
mark-at : (i u v : Nat) → Table → Table
mark-at i       u v []         = []
mark-at zero    u v (row ∷ T)  = mark-row u v row ∷ T
mark-at (suc i) u v (row ∷ T)  = row ∷ mark-at i u v T

mark : (u v : Nat) → Table → Table
mark u v = mark-at u u v

module _ (r : Request) (b : Nat) where

  -- `w`: is the pair wanted once the exclusion is gone?
  candidate : Table → (u v : Nat) (w : Bool) → Maybe Answers
  candidate T u v true  = decide b (mark u v T)
  candidate T u v false = nothing

  or-guard : (u v : Nat) → Maybe Answers → Route → Route
  or-guard u v (just l) q = guard u v l
  or-guard u v nothing  q = q

  tries : Table → Request → Route
  tries T []                 = no-route
  tries T (not-both u v ∷ l) = or-guard u v (candidate T u v (meant (without u v r) u v)) (tries T l)
  tries T (_ ∷ l)            = tries T l

  -- CA35B's guard comes first.
  after-names : Table → Maybe (Nat × Nat × Request) → Route
  after-names T nothing               = tries T r
  after-names T (just (u , v , rest)) = or-guard u v (candidate T u v (meant rest u v)) (tries T r)

  or-names : Table → Maybe Answers → Route
  or-names T (just l) = names l
  or-names T nothing  = after-names T (split r)

  from-table : Table → Route
  from-table T = or-names T (decide b T)

  quick : Route
  quick = from-table (table (meant r) b)

------------------------------------------------------------------------
-- 2. The marked table

private
  Same : Nat → Nat → Set
  Same m n = Σ ((m == n) ≡ true) (λ _ → m ≡ n) ⊎ Σ ((m == n) ≡ false) (λ _ → m ≡ n → ⊥)

  dec-same : (m n : Nat) → Same m n
  dec-same zero    zero    = inl (refl , refl)
  dec-same zero    (suc n) = inr (refl , λ ())
  dec-same (suc m) zero    = inr (refl , λ ())
  dec-same (suc m) (suc n) = by (dec-same m n)
    where
    by : Same m n → Same (suc m) (suc n)
    by (inl (e , p)) = inl (e , cong suc p)
    by (inr (e , k)) = inr (e , λ q → k (cong (_- 1) q))

  down≡ : {A : Set} (n : Nat) {p q : Nat → A} → ((y : Nat) → y ≤ n → p y ≡ q y) → down-from n p ≡ down-from n q
  down≡ zero    h = cong (_∷ []) (h 0 tt)
  down≡ (suc n) {p} {q} h = trans (cong (_∷ down-from n p) (h (suc n) (≤-self n))) (cong (q (suc n) ∷_) (down≡ n λ y y≤ → h y (≤-up y n y≤)))

  too-big : (y n : Nat) → y ≤ n → y ≡ suc n → ⊥
  too-big zero    n       h ()
  too-big (suc y) zero    h e = h
  too-big (suc y) (suc n) h e = too-big y n h (cong (_- 1) e)

  marked-row : (n v : Nat) (p q : Nat → Bool) → ((y : Nat) → (y ≡ v → ⊥) → p y ≡ q y) → q v ≡ true → mark-row n v (down-from n p) ≡ down-from n q
  marked-row zero v p q h t with dec-same 0 v
  ... | inl (e , refl) = cong (_∷ []) (sym t)
  ... | inr (e , k)    = cong (_∷ []) (trans (cong (λ a → if-then a true (p 0)) e) (h 0 k))
  marked-row (suc n) v p q h t with suc n == v | dec-same (suc n) v
  ... | _ | inl (refl , refl) = trans (cong (_∷ down-from n p) (sym t)) (cong (q (suc n) ∷_) (down≡ n λ y y≤ → h y (too-big y n y≤)))
  ... | _ | inr (refl , k)    = trans (cong (_∷ mark-row n v (down-from n p)) (h (suc n) k)) (cong (q (suc n) ∷_) (marked-row n v p q h t))

  marked-at : (b i u v : Nat) (f g : Nat → List Bool) → ((x : Nat) → (x ≡ i → ⊥) → f x ≡ g x) → mark-row u v (f i) ≡ g i → mark-at i u v (upto b f) ≡ upto b g
  marked-at zero    zero    u v f g h t = cong (_∷ []) t
  marked-at zero    (suc i) u v f g h t = cong (_∷ []) (h 0 λ ())
  marked-at (suc b) zero    u v f g h t = trans (cong (_∷ upto b (later f)) t) (cong (g 0 ∷_) (upto≡ b λ x _ → h (suc x) λ ()))
  marked-at (suc b) (suc i) u v f g h t = trans (cong (_∷ mark-at i u v (upto b (later f))) (h 0 λ ()))
    (cong (g 0 ∷_) (marked-at b i u v (later f) (later g) (λ x k → h (suc x) λ e → k (cong (_- 1) e)) t))

-- K wants what H wants, and perhaps the pair (u , v) too.
module _ (H K : Condition) (u v : Nat) (h : (x y : Nat) → (K x y && holds (not-both u v) x y) ≡ H x y) where

  private
    and-true : (a : Bool) → (a && true) ≡ a
    and-true true  = refl
    and-true false = refl

    and-false : (a : Bool) → (a && false) ≡ false
    and-false true  = refl
    and-false false = refl

    elsewhere : (x y : Nat) → ((x ≡ u) → (y ≡ v) → ⊥) → H x y ≡ K x y
    elsewhere x y k = trans (sym (h x y)) (trans (cong (K x y &&_) (cong not (apart (dec-same x u) (dec-same y v)))) (and-true (K x y)))
      where
      apart : Same x u → Same y v → ((x == u) && (y == v)) ≡ false
      apart (inl (_ , p)) (inl (_ , q)) = ⊥-elim (k p q)
      apart (inl (_ , _)) (inr (e , _)) = trans (cong ((x == u) &&_) e) (and-false (x == u))
      apart (inr (e , _)) _             = cong (_&& (y == v)) e

    itself : (n : Nat) → (n == n) ≡ true
    itself zero    = refl
    itself (suc n) = itself n

    not-there : H u v ≡ false
    not-there = trans (sym (h u v)) (trans (cong (K u v &&_) (trans (cong (λ a → not (a && (v == v))) (itself u)) (cong not (itself v)))) (and-false (K u v)))

  marked : K u v ≡ true → (b : Nat) → mark u v (table H b) ≡ table K b
  marked t b = marked-at b u u v (λ x → down-from x (H x)) (λ x → down-from x (K x)) (λ x k → down≡ x λ y _ → elsewhere x y λ e _ → k e)
    (marked-row u v (H u) (K u) (λ y k → elsewhere u y λ _ → k) t)

  unmarked : K u v ≡ false → (b : Nat) → table K b ≡ table H b
  unmarked t b = upto≡ b λ x _ → down≡ x λ y _ → by x y (dec-same x u) (dec-same y v)
    where
    by : (x y : Nat) → Same x u → Same y v → K x y ≡ H x y
    by x y (inl (_ , refl)) (inl (_ , refl)) = trans t (sym not-there)
    by x y (inl (_ , _))    (inr (_ , k))    = sym (elsewhere x y λ _ → k)
    by x y (inr (_ , k))    _                = sym (elsewhere x y λ e _ → k e)

  candidate-is : (r : Request) (b : Nat) → No-names H b → candidate r b (table H b) u v (K u v) ≡ view K b (names? K b)
  candidate-is r b un = by (K u v) refl
    where
    by : (w : Bool) → K u v ≡ w → candidate r b (table H b) u v w ≡ view K b (names? K b)
    by true  t = trans (cong (decide b) (marked t b)) (decide-is K b)
    by false t = trans (sym (no-view (names? H b))) (trans (sym (decide-is H b)) (trans (cong (decide b) (sym (unmarked t b))) (decide-is K b)))
      where
      no-view : (n : Named H b ⊎ No-names H b) → view H b n ≡ nothing
      no-view (inl n) = ⊥-elim (un _ _ (exact n))
      no-view (inr _) = refl

------------------------------------------------------------------------
-- 3. The route is CA36A's: the same names, or the same guard with the same names for the rest.

route-of : {r : Request} {b : Nat} → Selected r b → Route
route-of (inl (by-names n , _))             = names (list n)
route-of (inl (by-guard u v _ n _ _ , _)) = guard u v (list n)
route-of (inl (no-way _ , _))               = no-route
route-of (inr _)                            = no-route

private
  tried : {r l : Request} {b : Nat} → Σ (Plan r b) Works ⊎ None-of l r b → Route
  tried {r} {b = b} (inl p) = route-of {r} {b} (inl p)
  tried             (inr _) = no-route

  tries-are : (l r : Request) (b : Nat) (un : No-names (meant r) b) (h : (a : Statement) → a ∈ l → a ∈ r) → tried (try l r b un h) ≡ tries r b (table (meant r) b) l
  tries-are []                 r b un h = refl
  tries-are (x-equals k ∷ l)   r b un h with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries-are (x-differs k ∷ l)  r b un h with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries-are (y-equals k ∷ l)   r b un h with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries-are (y-differs k ∷ l)  r b un h with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries-are (y-less k ∷ l)     r b un h with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries-are (y-not-less k ∷ l) r b un h with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries-are (not-both u v ∷ l) r b un h
    rewrite candidate-is (meant r) (meant (without u v r)) u v (guarded u v r (h _ (inl refl))) r b un
    with names? (meant (without u v r)) b
  ... | inl n = refl
  ... | inr k with try l r b un (λ a i → h a (inr i)) | tries-are l r b un (λ a i → h a (inr i))
  ...   | inl _ | e = e
  ...   | inr _ | e = e

  -- After the refusal of names and of CA35B's guard
  then-tries : (r : Request) (b : Nat) (un : No-names (meant r) b) → route-of (from-plan r b (no-way un)) ≡ tries r b (table (meant r) b) r
  then-tries r b un with try r r b un (λ a i → i) | tries-are r r b un (λ a i → i)
  ... | inl _ | e = e
  ... | inr _ | e = e

quick-is : (r : Request) (b : Nat) → quick r b ≡ route-of (select r b)
quick-is r b = trans (cong (or-names r b (table (meant r) b)) (decide-is (meant r) b)) go
  where
  go : or-names r b (table (meant r) b) (view (meant r) b (names? (meant r) b)) ≡ route-of (select r b)
  go with names? (meant r) b
  ... | inl n  = refl
  ... | inr un with split r | splits r
  ...   | nothing              | _ = sym (then-tries r b un)
  ...   | just (u , v , rest) | h rewrite candidate-is (meant r) (meant rest) u v h r b un with names? (meant rest) b
  ...     | inl n = refl
  ...     | inr _ = sym (then-tries r b un)
