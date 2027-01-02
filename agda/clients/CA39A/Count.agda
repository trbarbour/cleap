{-# OPTIONS --safe --cubical-compatible #-}

module CA39A.Count where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA35B.Depths using (not; never; and-left; and-right)
open import CA35B.Language using (Condition; ≤-self; ≤-up)
open import CA39A.Depth

Point = Nat × Nat
Guards = List Point

len : Guards → Nat
len [] = 0
len (_ ∷ gs) = suc (len gs)

total : Nat → Condition → Nat
total b P = sum b λ x → mass (P x) x

eq : (m n : Nat) → (m == n) ≡ true → m ≡ n
eq zero zero h = refl
eq (suc m) (suc n) h = cong suc (eq m n h)

self : (m : Nat) → (m == m) ≡ true
self zero = refl
self (suc m) = self m

cut : Point → Condition → Condition
cut (u , v) P x y = P x y && not ((x == u) && (y == v))

apply : Guards → Condition → Condition
apply [] P = P
apply (g ∷ gs) P = apply gs (cut g P)

below : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
below zero b c p q = tt
below (suc a) (suc b) (suc c) p q = below a b c p q

up : (a b : Nat) → a + suc b ≡ suc (a + b)
up zero b = refl
up (suc a) b = cong suc (up a b)

impossible : (k : Nat) → suc k ≤ k → ⊥
impossible zero r = r
impossible (suc k) r = impossible k r

-- At most one summand can decrease, and that by at most one.
single : (n u : Nat) (p q : Nat → Nat) →
  ((i : Nat) → (i ≡ u → ⊥) → p i ≡ q i) → p u ≤ suc (q u) → sum n p ≤ suc (sum n q)
single zero zero p q h g = g
single zero (suc u) p q h g rewrite h 0 (λ ()) = ≤-up (q 0) (q 0) (≤-self (q 0))
single (suc n) u p q h g with suc n == u in e
... | false rewrite h (suc n) (λ r → never (subst (λ z → (suc n == z) ≡ true) r (self (suc n))) e)
  | sym (up (q (suc n)) (sum n q)) = plus (q (suc n)) (q (suc n)) (sum n p) (suc (sum n q))
    (≤-self (q (suc n))) (single n u p q h g)
... | true with eq (suc n) u e
...   | refl rewrite same n p q (λ i l → h i (λ r → impossible n (subst (_≤ n) r l))) =
  plus (p (suc n)) (suc (q (suc n))) (sum n q) (sum n q) g (≤-self (sum n q))

miss : (a b : Bool) → a ≡ (a && not (false && b))
miss true b = refl
miss false b = refl

different : (i u : Nat) → (i ≡ u → ⊥) → (i == u) ≡ false
different i u h with i == u in e
... | false = refl
... | true = ⊥-elim (h (eq i u e))

one-cut : (b : Nat) (P : Condition) (g : Point) → total b P ≤ suc (total b (cut g P))
one-cut b P (u , v) = single b u (λ x → mass (P x) x) (λ x → mass (Q x) x)
  (λ x h → same x _ _ λ y l → cong bit (away x h y))
  (single u v (λ y → bit (P u y)) (λ y → bit (Q u y))
    (λ y h → cong bit (other y h)) (unit (P u v) (Q u v)))
  where
  Q = cut (u , v) P
  away : (x : Nat) → (x ≡ u → ⊥) → (y : Nat) → P x y ≡ Q x y
  away x h y rewrite different x u h = miss (P x y) (y == v)
  other : (y : Nat) → (y ≡ v → ⊥) → P u y ≡ Q u y
  other y h rewrite self u | different y v h = miss (P u y) false
  unit : (a b : Bool) → bit a ≤ suc (bit b)
  unit true b = tt
  unit false b = tt

On : Nat → Condition → Condition → Set
On b P Q = (x y : Nat) → x ≤ b → y ≤ x → P x y ≡ Q x y

many : (b : Nat) (P H : Condition) (gs : Guards) → On b (apply gs P) H →
  total b P ≤ len gs + total b H
many b P H [] h rewrite same b (λ x → mass (P x) x) (λ x → mass (H x) x)
  (λ x l → same x _ _ λ y r → cong bit (h x y l r)) = ≤-self (total b H)
many b P H (g ∷ gs) h = below (total b P) (suc (total b (cut g P))) (suc (len gs + total b H))
  (one-cut b P g) (many b (cut g P) H gs h)

collect : Nat → (Nat → Guards) → Guards
collect zero f = f 0
collect (suc n) f = f (suc n) ++ collect n f

join : (gs hs : Guards) → len (gs ++ hs) ≡ len gs + len hs
join [] hs = refl
join (g ∷ gs) hs = cong suc (join gs hs)

lengths : (n : Nat) (f : Nat → Guards) → len (collect n f) ≡ sum n (λ i → len (f i))
lengths zero f = refl
lengths (suc n) f rewrite join (f (suc n)) (collect n f) | lengths n f = refl

put : (n : Nat) (f : Nat → Guards) (i : Nat) → i ≤ n → {p : Point} → p ∈ f i → p ∈ collect n f
put zero f zero l h = h
put (suc n) f i l h with split≤ i n l
... | inl refl = ∈-++ˡ (f (suc n)) h
... | inr r = ∈-++ʳ (f (suc n)) (put n f i r h)

get : (n : Nat) (f : Nat → Guards) {p : Point} → p ∈ collect n f → Σ Nat λ i → p ∈ f i
get zero f h = 0 , h
get (suc n) f h with ∈-++⁻ (f (suc n)) h
... | inl r = suc n , r
... | inr r = get n f r

emit : Point → Bool → Guards
emit p true = p ∷ []
emit p false = []

line : Condition → Nat → Nat → Guards
line E x y = emit (x , y) (E x y)

lines : Condition → Nat → Guards
lines E x = collect x (line E x)

list-of : Nat → Condition → Guards
list-of b E = collect b (lines E)

length-of : (b : Nat) (E : Condition) → len (list-of b E) ≡ total b E
length-of b E = trans (lengths b (lines E)) (same b _ _ λ x l →
  trans (lengths x (line E x)) (same x _ _ λ y r → emitted (x , y) (E x y)))
  where
  emitted : (p : Point) (a : Bool) → len (emit p a) ≡ bit a
  emitted p true = refl
  emitted p false = refl

inside : (b : Nat) (E : Condition) (x y : Nat) → x ≤ b → y ≤ x → E x y ≡ true → (x , y) ∈ list-of b E
inside b E x y l r e = put b (lines E) x l (put x (line E x) y r
  (subst (λ z → (x , y) ∈ emit (x , y) z) (sym e) (inl refl)))

only : (b : Nat) (E : Condition) (x y : Nat) → (x , y) ∈ list-of b E → E x y ≡ true
only b E x y h = let i , t = get b (lines E) h ; j , s = get i (line E i) t in go i j (E i j) refl s
  where
  go : (i j : Nat) (a : Bool) → E i j ≡ a → (x , y) ∈ emit (i , j) a → E x y ≡ true
  go i j true e (inl r) = subst (λ p → E (fst p) (snd p) ≡ true) r e

kept : (gs : Guards) (P : Condition) (x y : Nat) → apply gs P x y ≡ true →
  (P x y ≡ true) × ((x , y) ∈ gs → ⊥)
kept [] P x y h = h , λ ()
kept ((u , v) ∷ gs) P x y h = and-left (P x y) _ a , λ { (inl e) → bad e ; (inr r) → snd rec r }
  where
  rec = kept gs (cut (u , v) P) x y h
  a = fst rec
  bad : _≡_ {A = Point} (u , v) (x , y) → ⊥
  bad e = never (and-right (P x y) _ a) (cong not (both e))
    where
    both : _≡_ {A = Point} (u , v) (x , y) → ((x == u) && (y == v)) ≡ true
    both r rewrite cong fst r | cong snd r | self x | self y = refl

retain : (gs : Guards) (P : Condition) (x y : Nat) → P x y ≡ true →
  ((x , y) ∈ gs → ⊥) → apply gs P x y ≡ true
retain [] P x y h g = h
retain ((u , v) ∷ gs) P x y h g = retain gs (cut (u , v) P) x y a (λ r → g (inr r))
  where
  a : cut (u , v) P x y ≡ true
  a rewrite h with (x == u) && (y == v) in e
  ... | false = refl
  ... | true = ⊥-elim (g (inl (pair-eq (eq x u (and-left (x == u) _ e)) (eq y v (and-right (x == u) _ e)))))
    where
    pair-eq : {i j k l : Nat} → i ≡ k → j ≡ l → _≡_ {A = Point} (k , l) (i , j)
    pair-eq refl refl = refl

extra : Condition → Condition → Condition
extra P H x y = P x y && not (H x y)

Contains : Nat → Condition → Condition → Set
Contains b P H = (x y : Nat) → x ≤ b → y ≤ x → H x y ≡ true → P x y ≡ true

exactly : (b : Nat) (P H : Condition) → Contains b P H → On b (apply (list-of b (extra P H)) P) H
exactly b P H h x y l r with H x y in e
... | true = retain gs P x y (h x y l r e) (λ m → never (and-right (P x y) _ (only b (extra P H) x y m)) (cong not e))
  where gs = list-of b (extra P H)
... | false with apply (list-of b (extra P H)) P x y in a
...   | false = refl
...   | true = ⊥-elim (snd k (inside b (extra P H) x y l r (yes (fst k) e)))
  where
  k = kept (list-of b (extra P H)) P x y a
  yes : {u v : Bool} → u ≡ true → v ≡ false → (u && not v) ≡ true
  yes refl refl = refl

swap : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
swap zero zero c d = refl
swap zero (suc b) c d rewrite up c (b + d) = cong suc (swap 0 b c d)
swap (suc a) b c d = cong suc (swap a b c d)

distribute : (n : Nat) (f g h : Nat → Nat) → ((i : Nat) → i ≤ n → f i ≡ g i + h i) →
  sum n f ≡ sum n g + sum n h
distribute zero f g h p = p 0 tt
distribute (suc n) f g h p rewrite p (suc n) (≤-self n) | distribute n f g h (λ i l → p i (≤-up i n l))
  = swap (g (suc n)) (h (suc n)) (sum n g) (sum n h)

partition : (b : Nat) (P H : Condition) → Contains b P H → total b P ≡ total b (extra P H) + total b H
partition b P H h = distribute b (λ x → mass (P x) x) (λ x → mass (extra P H x) x) (λ x → mass (H x) x)
  λ x l → distribute x (λ y → bit (P x y)) (λ y → bit (extra P H x y)) (λ y → bit (H x y))
    λ y r → part (P x y) (H x y) (h x y l r)
  where
  part : (a c : Bool) → (c ≡ true → a ≡ true) → bit a ≡ bit (a && not c) + bit c
  part false false g = refl
  part false true g = never (g refl) refl
  part true false g = refl
  part true true g = refl

cancel : (a b n : Nat) → a + n ≤ b + n → a ≤ b
cancel zero b n h = tt
cancel (suc a) (suc b) n h = cancel a b n h
cancel (suc a) zero n h = ⊥-elim (impossible n (below (suc n) (suc (a + n)) n
  (plus 0 a n n tt (≤-self n)) h))
