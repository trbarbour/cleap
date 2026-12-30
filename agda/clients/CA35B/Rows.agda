{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: the complete rows of `bundle`, with x, y and z, and what a search has of them. A
-- search that ended has all rows that its draws leave, and one that was cut has some of them, in
-- the same order.
module CA35B.Rows where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import Kics.Runtime
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (when)
open import CA33B.Draws using (Draw; fixed; ask; walk-rest)
open import CA33Q.Names using (left-of)
open import CA34A.Bundle using (weight)
open import CA35B.Depths
open import CA35B.Guarded using (branches)

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. Lists

down : Nat → List Nat
down zero    = 0 ∷ []
down (suc m) = suc m ∷ down m

sift : (A → Bool) → List A → List A
sift p []       = []
sift p (x ∷ xs) = when (p x) (x ∷ []) ++ sift p xs

private
  ++-assoc : (xs : List A) {ys zs : List A} → ((xs ++ ys) ++ zs) ≡ (xs ++ (ys ++ zs))
  ++-assoc []       = refl
  ++-assoc (x ∷ xs) = cong (x ∷_) (++-assoc xs)

  _⧺[] : (xs : List A) → (xs ++ []) ≡ xs
  [] ⧺[]       = refl
  (x ∷ xs) ⧺[] = cong (x ∷_) (xs ⧺[])

  ++≡ : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → (xs ++ ys) ≡ (xs′ ++ ys′)
  ++≡ refl refl = refl

  each-none : (xs : List A) → each xs (λ _ → []) ≡ ([] {A = B})
  each-none []       = refl
  each-none (x ∷ xs) = each-none xs

each-++ : (xs : List A) {ys : List A} (f : A → List B) → each (xs ++ ys) f ≡ (each xs f ++ each ys f)
each-++ []       f = refl
each-++ (x ∷ xs) f = trans (cong (f x ++_) (each-++ xs f)) (sym (++-assoc (f x)))

each≡ : (xs : List A) {f g : A → List B} → ((x : A) → f x ≡ g x) → each xs f ≡ each xs g
each≡ []       h = refl
each≡ (x ∷ xs) h = ++≡ (h x) (each≡ xs h)

-- On the numbers up to m the values up to m matter.
each-down : (m : Nat) {f g : Nat → List B} → ((v : Nat) → v ≤ m → f v ≡ g v) → each (down m) f ≡ each (down m) g
each-down zero    h = ++≡ (h 0 tt) refl
each-down (suc m) h = ++≡ (h (suc m) (≤-self m)) (each-down m λ v v≤ → h v (up v m v≤))
  where
  ≤-self : (m : Nat) → m ≤ m
  ≤-self zero    = tt
  ≤-self (suc m) = ≤-self m
  up : (v m : Nat) → v ≤ m → v ≤ suc m
  up zero    m       h = tt
  up (suc v) (suc m) h = up v m h

each-sift : (p : A → Bool) (xs : List A) (f : A → List B) → each (sift p xs) f ≡ each xs λ x → when (p x) (f x)
each-sift p []       f = refl
each-sift p (x ∷ xs) f = trans (each-++ (when (p x) (x ∷ [])) f) (++≡ (at (p x)) (each-sift p xs f))
  where
  at : (b : Bool) → each (when b (x ∷ [])) f ≡ when b (f x)
  at true  = f x ⧺[]
  at false = refl

sift-++ : (p : A → Bool) (xs ys : List A) → sift p (xs ++ ys) ≡ (sift p xs ++ sift p ys)
sift-++ p []       ys = refl
sift-++ p (x ∷ xs) ys = trans (cong (when (p x) (x ∷ []) ++_) (sift-++ p xs ys)) (sym (++-assoc (when (p x) (x ∷ []))))

when-each : (b : Bool) (xs : List A) (f : A → List B) → when b (each xs f) ≡ each xs λ x → when b (f x)
when-each true  xs f = refl
when-each false xs f = sym (each-none xs)

when-when : (a b : Bool) (xs : List A) → when a (when b xs) ≡ when (a && b) xs
when-when true  b xs = refl
when-when false b xs = refl

-- The first list is in the second one, in order.
infix 4 _⊑_
_⊑_ : List A → List A → Set
[]       ⊑ ys       = ⊤
(x ∷ xs) ⊑ []       = ⊥
(x ∷ xs) ⊑ (y ∷ ys) = ((x ≡ y) × (xs ⊑ ys)) ⊎ ((x ∷ xs) ⊑ ys)

⊑-self : (xs : List A) → xs ⊑ xs
⊑-self []       = tt
⊑-self (x ∷ xs) = inl (refl , ⊑-self xs)

private
  skip : {y : A} (zs : List A) {vs : List A} → zs ⊑ vs → zs ⊑ (y ∷ vs)
  skip []       h = tt
  skip (z ∷ zs) h = inr h

  ⊑-++ : (xs ys : List A) {zs ws : List A} → xs ⊑ ys → zs ⊑ ws → (xs ++ zs) ⊑ (ys ++ ws)
  ⊑-++ []       []       h k = k
  ⊑-++ []       (y ∷ ys) {zs} {ws} h k = skip zs (⊑-++ [] ys {zs} {ws} h k)
  ⊑-++ (x ∷ xs) (y ∷ ys) (inl (e , h)) k = inl (e , ⊑-++ xs ys h k)
  ⊑-++ (x ∷ xs) (y ∷ ys) (inr h)       k = inr (⊑-++ (x ∷ xs) ys h k)

------------------------------------------------------------------------
-- 2. An outcome has some rows of a list, and all if it ended.

record Of (xs : List A) (o : Outcome A) : Set where
  constructor of
  field
    part : answers o ⊑ xs
    all  : Exhausted (status o) → answers o ≡ xs
open Of public

private
  both-ended : (p q : Status) → Exhausted (both p q) → Exhausted p × Exhausted q
  both-ended exhausted q e = tt , e

  joined : {xs ys : List A} (o u : Outcome A) → Of xs o → Of ys u → Of (xs ++ ys) (join o u)
  joined {xs = xs} (outcome as p) (outcome bs q) (of s a) (of t b) =
    of (⊑-++ as xs s t) λ e → let e₁ , e₂ = both-ended p q e in ++≡ (a e₁) (b e₂)

-- The numbers of a draw, in the search's order
nums : Draw → List Nat
nums (fixed v) = v ∷ []
nums (ask v d) = v ∷ nums d

walked : (f : Nat) (d : Draw) (K : Nat → Nat → Outcome A) (L : Nat → List A) → ((v g : Nat) → Of (L v) (K v g)) → Of (each (nums d) L) (walk-rest f d K)
walked f       (fixed v) K L h = of (subst (_⊑ (L v ++ [])) (answers (K v f) ⧺[]) (⊑-++ (answers (K v f)) (L v) (part (h v f)) tt)) λ e → trans (all (h v f) e) (sym (L v ⧺[]))
walked zero    (ask v d) K L h = of tt λ ()
walked (suc f) (ask v d) K L h = joined (K v f) (walk-rest f d K) (h v f) (walked f d K L h)

private
  paid : (t k : Nat) (o : Outcome A) (xs : List A) → Of xs o → Of (when (t == k) xs) (only-if t k o)
  paid zero    zero    o xs h = h
  paid zero    (suc k) o xs h = of tt λ _ → refl
  paid (suc t) zero    o xs h = of tt λ _ → refl
  paid (suc t) (suc k) o xs h = paid t k o xs h

rows-of : (t : Nat) (dx : Draw) (dy : Nat → Draw) (dz : Draw) (fuel : Nat) (K : Nat → Nat → Nat → Outcome A) (L : Nat → Nat → Nat → List A)
        → ((x y z : Nat) → Of (L x y z) (K x y z))
        → Of (each (nums dx) λ x → each (nums (dy x)) λ y → each (nums dz) λ z → when (t == weight x y z) (L x y z)) (branches t dx dy dz fuel K)
rows-of t dx dy dz fuel K L h = walked fuel dx _ _ λ x f → walked f (dy x) _ _ λ y g → walked g dz _ _ λ z _ → paid t (weight x y z) (K x y z) (L x y z) (h x y z)

------------------------------------------------------------------------
-- 3. What answers leave of a draw, as a part of all its numbers

private
  self-less : (m : Nat) → (m - m) ≡ 0
  self-less zero    = refl
  self-less (suc m) = self-less m

  one-more : (m v : Nat) → v ≤ m → (suc m - v) ≡ suc (m - v)
  one-more m       zero    p = refl
  one-more (suc m) (suc v) p = one-more m v p

sift-down : (m : Nat) {p q : Nat → Bool} → ((v : Nat) → v ≤ m → p v ≡ q v) → sift p (down m) ≡ sift q (down m)
sift-down m {p} {q} h = trans (as-each p (down m)) (trans (each-down m λ v v≤ → cong (λ b → when b (v ∷ [])) (h v v≤)) (sym (as-each q (down m))))
  where
  as-each : (p : Nat → Bool) (xs : List Nat) → sift p xs ≡ each xs λ v → when (p v) (v ∷ [])
  as-each p []       = refl
  as-each p (x ∷ xs) = cong (when (p x) (x ∷ []) ++_) (as-each p xs)

none-left : (m : Nat) → sift (λ _ → false) (down m) ≡ []
none-left zero    = refl
none-left (suc m) = none-left m

nums-left : (a : Nat → Maybe Bool) (m : Nat) → nums (left-of a m) ≡ sift (λ v → keeps (λ k → a (m - k)) m (m - v)) (down m)
nums-left a zero    = refl
nums-left a (suc m) = trans step (sym (++≡ first rest-of))
  where
  F = λ k → a (suc m - k)
  first : when (keeps F (suc m) (m - m)) (suc m ∷ []) ≡ when (not-no (a (suc m))) (suc m ∷ [])
  first = cong (λ k → when (keeps F (suc m) k) (suc m ∷ [])) (self-less m)
  rest-of : sift (λ v → keeps F (suc m) (suc m - v)) (down m) ≡ sift (λ v → not-yes (a (suc m)) && keeps (λ k → a (m - k)) m (m - v)) (down m)
  rest-of = sift-down m λ v v≤ → cong (keeps F (suc m)) (one-more m v v≤)
  step : nums (left-of a (suc m)) ≡ (when (not-no (a (suc m))) (suc m ∷ []) ++ sift (λ v → not-yes (a (suc m)) && keeps (λ k → a (m - k)) m (m - v)) (down m))
  step with a (suc m)
  ... | just false = cong (suc m ∷_) (sym (none-left m))
  ... | just true  = nums-left a m
  ... | nothing    = cong (suc m ∷_) (nums-left a m)

nums-open : (m : Nat) → nums (left-of (λ _ → nothing) m) ≡ down m
nums-open zero    = refl
nums-open (suc m) = cong (suc m ∷_) (nums-open m)

------------------------------------------------------------------------
-- 4. The complete rows, before anything is forgotten

Row : Set
Row = Nat × Nat × Nat

rows : (b t c : Nat) → List Row
rows b t c = each (down b) λ x → each (down x) λ y → each (down c) λ z → when (t == weight x y z) ((x , y , z) ∷ [])

-- What a user sees of one
shown : Row → Nat × Nat
shown (x , y , z) = x + y , z

-- Filtered by a condition on x and y, and then shown
wanted : (Nat → Nat → Bool) → (b t c : Nat) → List (Nat × Nat)
wanted H b t c = each (sift (λ { (x , y , z) → H x y }) (rows b t c)) λ r → shown r ∷ []

-- The same rows, drawn from what conditions on the draws leave
from-parts : (p : Nat → Bool) (q : Nat → Nat → Bool) (H : Nat → Nat → Bool) (g : Nat → Nat → Bool) (b t c : Nat)
           → ((x y : Nat) → x ≤ b → y ≤ x → ((p x && q x y) && g x y) ≡ H x y)
           → (each (sift p (down b)) λ x → each (sift (q x) (down x)) λ y → each (down c) λ z → when (t == weight x y z) (when (g x y) ((x + y , z) ∷ []))) ≡ wanted H b t c
from-parts p q H g b t c h =
  trans (each-sift p (down b) _)
  (trans (each-down b λ x x≤ → trans (cong (when (p x)) (each-sift (q x) (down x) _))
    (trans (when-each (p x) (down x) _) (each-down x λ y y≤ → at x y (h x y x≤ y≤))))
  (sym (trans (each-sift _ (rows b t c) _) (trans (unfold (λ { (x , y , z) → when (H x y) ((x + y , z) ∷ []) })) refl))))
  where
  each-each : {C : Set} (xs : List A) (f : A → List B) (g : B → List C) → each (each xs f) g ≡ each xs λ x → each (f x) g
  each-each []       f g = refl
  each-each (x ∷ xs) f g = trans (each-++ (f x) g) (cong (each (f x) g ++_) (each-each xs f g))

  unfold : (g : Row → List (Nat × Nat)) → each (rows b t c) g ≡ each (down b) λ x → each (down x) λ y → each (down c) λ z → when (t == weight x y z) (g (x , y , z))
  unfold g = trans (each-each (down b) _ g) (each≡ (down b) λ x → trans (each-each (down x) _ g) (each≡ (down x) λ y →
    trans (each-each (down c) _ g) (each≡ (down c) λ z → under (t == weight x y z) (x , y , z))))
    where
    under : (b : Bool) (r : Row) → each (when b (r ∷ [])) g ≡ when b (g r)
    under true  r = g r ⧺[]
    under false r = refl

  swap : (a b : Bool) (xs : List A) → when a (when b xs) ≡ when b (when a xs)
  swap true  b     xs = refl
  swap false true  xs = refl
  swap false false xs = refl

  at : (x y : Nat) → ((p x && q x y) && g x y) ≡ H x y
     → when (p x) (when (q x y) (each (down c) λ z → when (t == weight x y z) (when (g x y) ((x + y , z) ∷ []))))
     ≡ each (down c) λ z → when (t == weight x y z) (when (H x y) ((x + y , z) ∷ []))
  at x y e = trans (when-when (p x) (q x y) _) (trans (when-each (p x && q x y) (down c) _) (each≡ (down c) λ z →
    trans (swap (p x && q x y) (t == weight x y z) _) (cong (when (t == weight x y z)) (trans (when-when (p x && q x y) (g x y) _) (cong (λ b → when b _) e)))))
