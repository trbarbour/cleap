{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, the laws of the map: what is found after each change, what each change does to a
-- sum over all entries, how many nodes a search meets, and how many nodes there are.
module CA32K.Laws where

open import Kics.Base
open import Agda.Builtin.Nat using (div-helper ; _*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-assoc ; +-zero ; +-suc ; +-comm ; +-mono ; more ; reflexive)
open import CA14C.Project using () renaming (size to length)
open import CA32K.Index

private variable
  E F : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

------------------------------------------------------------------------
-- 1. A path has its name back, so different names have different paths.

bit : Bool → Nat
bit false = 0
bit true  = 1

back : Path → Nat
back []      = 0
back (b ∷ p) = suc (bit b + (back p + back p))

private
  later : (k n : Nat) → div-helper (suc k) 1 n 1 ≡ suc (div-helper k 1 n 1)
  later k zero          = refl
  later k (suc zero)    = refl
  later k (suc (suc n)) = later (suc k) n

half-more : (n : Nat) → half (suc (suc n)) ≡ suc (half n)
half-more n = later 0 n

halves : (n : Nat) → bit (odd n) + (half n + half n) ≡ n
halves zero          = refl
halves (suc zero)    = refl
halves (suc (suc n)) = trans (cong (λ h → bit (odd n) + (h + h)) (half-more n))
  (trans (cong (bit (odd n) +_) (cong suc (+-suc (half n) (half n))))
  (trans (+-suc (bit (odd n)) (suc (half n + half n))) (cong suc (trans (+-suc (bit (odd n)) (half n + half n)) (cong suc (halves n))))))

half-less : (n : Nat) → half n ≤ n
half-less n = subst (half n ≤_) (halves n) (≤-trans (half n) (half n + half n) (bit (odd n) + (half n + half n)) (more (half n) (half n)) (more (bit (odd n)) (half n + half n)))

back-in : (k n : Nat) → n ≤ k → back (path-in k n) ≡ n
back-in zero    zero    l = refl
back-in (suc k) zero    l = refl
back-in (suc k) (suc n) l = cong suc (trans (cong (λ h → bit (odd n) + (h + h)) (back-in k (half n) (≤-trans (half n) n k (half-less n) l))) (halves n))

back-path : (n : Nat) → back (path n) ≡ n
back-path n = back-in n n (≤-refl n)

same-name : (m n : Nat) → path m ≡ path n → m ≡ n
same-name m n e = trans (sym (back-path m)) (trans (cong back e) (back-path n))

------------------------------------------------------------------------
-- 2. What is found after a change

private
  tail-same : {b : Bool} {p q : Path} → p ≡ q → _≡_ {A = Path} (b ∷ p) (b ∷ q)
  tail-same refl = refl

trim-find : (x : Maybe E) (l r : Index E) (p : Path) → find (trim x l r) p ≡ find (node l x r) p
trim-find (just e) l              r              p           = refl
trim-find nothing  leaf           leaf           []          = refl
trim-find nothing  leaf           leaf           (false ∷ p) = refl
trim-find nothing  leaf           leaf           (true ∷ p)  = refl
trim-find nothing  leaf           (node _ _ _)   p           = refl
trim-find nothing  (node _ _ _)   r              p           = refl

find-put : (p : Path) (e : E) (T : Index E) → find (put p e T) p ≡ just e
find-put []          e leaf         = refl
find-put []          e (node l x r) = refl
find-put (false ∷ p) e leaf         = find-put p e leaf
find-put (false ∷ p) e (node l x r) = find-put p e l
find-put (true ∷ p)  e leaf         = find-put p e leaf
find-put (true ∷ p)  e (node l x r) = find-put p e r

find-put-other : (p q : Path) (e : E) (T : Index E) → (p ≡ q → ⊥) → find (put p e T) q ≡ find T q
find-put-other []          []          e T            d = ⊥-elim (d refl)
find-put-other []          (false ∷ q) e leaf         d = refl
find-put-other []          (false ∷ q) e (node l x r) d = refl
find-put-other []          (true ∷ q)  e leaf         d = refl
find-put-other []          (true ∷ q)  e (node l x r) d = refl
find-put-other (false ∷ p) []          e leaf         d = refl
find-put-other (false ∷ p) []          e (node l x r) d = refl
find-put-other (false ∷ p) (false ∷ q) e leaf         d = find-put-other p q e leaf (λ s → d (tail-same s))
find-put-other (false ∷ p) (false ∷ q) e (node l x r) d = find-put-other p q e l (λ s → d (tail-same s))
find-put-other (false ∷ p) (true ∷ q)  e leaf         d = refl
find-put-other (false ∷ p) (true ∷ q)  e (node l x r) d = refl
find-put-other (true ∷ p)  []          e leaf         d = refl
find-put-other (true ∷ p)  []          e (node l x r) d = refl
find-put-other (true ∷ p)  (false ∷ q) e leaf         d = refl
find-put-other (true ∷ p)  (false ∷ q) e (node l x r) d = refl
find-put-other (true ∷ p)  (true ∷ q)  e leaf         d = find-put-other p q e leaf (λ s → d (tail-same s))
find-put-other (true ∷ p)  (true ∷ q)  e (node l x r) d = find-put-other p q e r (λ s → d (tail-same s))

find-drop : (p : Path) (T : Index E) → find (drop p T) p ≡ nothing
find-drop []          leaf         = refl
find-drop (b ∷ p)     leaf         = refl
find-drop []          (node l x r) = trim-find nothing l r []
find-drop (false ∷ p) (node l x r) = trans (trim-find x (drop p l) r (false ∷ p)) (find-drop p l)
find-drop (true ∷ p)  (node l x r) = trans (trim-find x l (drop p r) (true ∷ p)) (find-drop p r)

find-drop-other : (p q : Path) (T : Index E) → (p ≡ q → ⊥) → find (drop p T) q ≡ find T q
find-drop-other []          q           leaf         d = refl
find-drop-other (b ∷ p)     q           leaf         d = refl
find-drop-other []          []          (node l x r) d = ⊥-elim (d refl)
find-drop-other []          (false ∷ q) (node l x r) d = trim-find nothing l r (false ∷ q)
find-drop-other []          (true ∷ q)  (node l x r) d = trim-find nothing l r (true ∷ q)
find-drop-other (false ∷ p) []          (node l x r) d = trim-find x (drop p l) r []
find-drop-other (false ∷ p) (false ∷ q) (node l x r) d = trans (trim-find x (drop p l) r (false ∷ q)) (find-drop-other p q l (λ s → d (tail-same s)))
find-drop-other (false ∷ p) (true ∷ q)  (node l x r) d = trim-find x (drop p l) r (true ∷ q)
find-drop-other (true ∷ p)  []          (node l x r) d = trim-find x l (drop p r) []
find-drop-other (true ∷ p)  (false ∷ q) (node l x r) d = trim-find x l (drop p r) (false ∷ q)
find-drop-other (true ∷ p)  (true ∷ q)  (node l x r) d = trans (trim-find x l (drop p r) (true ∷ q)) (find-drop-other p q r (λ s → d (tail-same s)))

find-each : (g : E → F) (T : Index E) (p : Path) → find (each g T) p ≡ map-maybe g (find T p)
find-each g leaf         p           = refl
find-each g (node l x r) []          = refl
find-each g (node l x r) (false ∷ p) = find-each g l p
find-each g (node l x r) (true ∷ p)  = find-each g r p

------------------------------------------------------------------------
-- 3. Sums over all entries

module _ (f : E → Nat) where

  trim-total : (x : Maybe E) (l r : Index E) → total f (trim x l r) ≡ total f (node l x r)
  trim-total (just e) l            r            = refl
  trim-total nothing  leaf         leaf         = refl
  trim-total nothing  leaf         (node _ _ _) = refl
  trim-total nothing  (node _ _ _) r            = refl

  private
    -- A number that comes from the left side or from the right side is brought to the front.
    from-left : (x e l r : Nat) → x + ((e + l) + r) ≡ e + (x + (l + r))
    from-left x e l r = trans (cong (x +_) (+-assoc e l r)) (trans (sym (+-assoc x e (l + r))) (trans (cong (_+ (l + r)) (+-comm x e)) (+-assoc e x (l + r))))
    from-right : (x e l r : Nat) → x + (l + (e + r)) ≡ e + (x + (l + r))
    from-right x e l r = trans (cong (x +_) (trans (sym (+-assoc l e r)) (cong (_+ r) (+-comm l e)))) (from-left x e l r)

  -- What was there before doesn't count any longer.
  total-put : (p : Path) (e : E) (T : Index E) → total f (put p e T) ≡ f e + total f (drop p T)
  total-put []          e leaf         = refl
  total-put []          e (node l x r) = cong (f e +_) (sym (trim-total nothing l r))
  total-put (false ∷ p) e leaf         = trans (+-zero (total f (put p e leaf))) (trans (total-put p e leaf) (cong (λ T → f e + total f T) (drop-leaf p)))
    where
    drop-leaf : (p : Path) → drop p (leaf {E}) ≡ leaf
    drop-leaf []      = refl
    drop-leaf (_ ∷ _) = refl
  total-put (false ∷ p) e (node l x r) = trans (cong (λ n → of-maybe f x + (n + total f r)) (total-put p e l))
    (trans (from-left (of-maybe f x) (f e) (total f (drop p l)) (total f r)) (cong (f e +_) (sym (trim-total x (drop p l) r))))
  total-put (true ∷ p)  e leaf         = trans (total-put p e leaf) (cong (λ T → f e + total f T) (drop-leaf p))
    where
    drop-leaf : (p : Path) → drop p (leaf {E}) ≡ leaf
    drop-leaf []      = refl
    drop-leaf (_ ∷ _) = refl
  total-put (true ∷ p)  e (node l x r) = trans (cong (λ n → of-maybe f x + (total f l + n)) (total-put p e r))
    (trans (from-right (of-maybe f x) (f e) (total f l) (total f (drop p r))) (cong (f e +_) (sym (trim-total x l (drop p r)))))

  total-drop : (p : Path) (T : Index E) → total f T ≡ of-maybe f (find T p) + total f (drop p T)
  total-drop []          leaf         = refl
  total-drop (b ∷ p)     leaf         = refl
  total-drop []          (node l x r) = cong (of-maybe f x +_) (sym (trim-total nothing l r))
  total-drop (false ∷ p) (node l x r) = trans (cong (λ n → of-maybe f x + (n + total f r)) (total-drop p l))
    (trans (from-left (of-maybe f x) (of-maybe f (find l p)) (total f (drop p l)) (total f r)) (cong (of-maybe f (find l p) +_) (sym (trim-total x (drop p l) r))))
  total-drop (true ∷ p)  (node l x r) = trans (cong (λ n → of-maybe f x + (total f l + n)) (total-drop p r))
    (trans (from-right (of-maybe f x) (of-maybe f (find r p)) (total f l) (total f (drop p r))) (cong (of-maybe f (find r p) +_) (sym (trim-total x l (drop p r)))))

total-each : (f : F → Nat) (g : E → F) (T : Index E) → total f (each g T) ≡ total (λ e → f (g e)) T
total-each f g leaf         = refl
total-each f g (node l x r) = two _+_ (by x) (two _+_ (total-each f g l) (total-each f g r))
  where
  by : (x : Maybe _) → of-maybe f (map-maybe g x) ≡ of-maybe (λ e → f (g e)) x
  by nothing  = refl
  by (just _) = refl

------------------------------------------------------------------------
-- 4. How long a search is. It meets one node, or the end, for each step of the path and one more.

met : Index E → Path → Nat
met leaf         p           = 1
met (node l x r) []          = 1
met (node l x r) (false ∷ p) = suc (met l p)
met (node l x r) (true ∷ p)  = suc (met r p)

met-few : (T : Index E) (p : Path) → met T p ≤ suc (length p)
met-few leaf         p           = tt
met-few (node l x r) []          = tt
met-few (node l x r) (false ∷ p) = met-few l p
met-few (node l x r) (true ∷ p)  = met-few r p

-- The greatest name with so many steps: 0, 2, 6, 14, 30 and so on
greatest : Nat → Nat
greatest zero    = 0
greatest (suc d) = suc (suc (greatest d + greatest d))

private
  half-fits : (n g : Nat) → n ≤ suc (g + g) → half n ≤ g
  half-fits zero          g       l = tt
  half-fits (suc zero)    g       l = tt
  half-fits (suc (suc n)) zero    ()
  half-fits (suc (suc n)) (suc g) l = subst (_≤ suc g) (sym (half-more n)) (half-fits n g (subst (n ≤_) (+-suc g g) l))

path-short-in : (d k n : Nat) → n ≤ greatest d → length (path-in k n) ≤ d
path-short-in d       zero    n       l = tt
path-short-in d       (suc k) zero    l = tt
path-short-in zero    (suc k) (suc n) ()
path-short-in (suc d) (suc k) (suc n) l = path-short-in d k (half n) (half-fits n (greatest d) l)

path-short : (d n : Nat) → n ≤ greatest d → length (path n) ≤ d
path-short d n l = path-short-in d n n l

------------------------------------------------------------------------
-- 5. How large the map is. No branch is empty, so each node stands above an entry.

nodes : Index E → Nat
nodes leaf         = 0
nodes (node l x r) = suc (nodes l + nodes r)

entries : Index E → Nat
entries = total (λ _ → 1)

-- At most so deep, and an entry in each branch
Neat : Nat → Index E → Set
Neat d       leaf           = ⊤
Neat zero    T@(node l x r) = (1 ≤ entries T) × ((l ≡ leaf) × (r ≡ leaf))
Neat (suc d) T@(node l x r) = (1 ≤ entries T) × (Neat d l × Neat d r)

private
  neat-leaf : (E : Set) (d : Nat) → Neat d (leaf {E})
  neat-leaf E zero    = tt
  neat-leaf E (suc d) = tt

  some : (x : Maybe E) (l r : Index E) → 1 ≤ entries l ⊎ 1 ≤ entries r → 1 ≤ entries (node l x r)
  some x l r (inl h) = ≤-trans 1 (entries l + entries r) (of-maybe (λ _ → 1) x + (entries l + entries r)) (≤-trans 1 (entries l) (entries l + entries r) h (subst (entries l ≤_) (+-comm (entries r) (entries l)) (more (entries r) (entries l)))) (more (of-maybe (λ _ → 1) x) (entries l + entries r))
  some x l r (inr h) = ≤-trans 1 (entries l + entries r) (of-maybe (λ _ → 1) x + (entries l + entries r)) (≤-trans 1 (entries r) (entries l + entries r) h (more (entries l) (entries r))) (more (of-maybe (λ _ → 1) x) (entries l + entries r))

  has : (p : Path) (e : E) (T : Index E) → 1 ≤ entries (put p e T)
  has p e T = subst (1 ≤_) (sym (total-put (λ _ → 1) p e T)) tt

put-neat : (d : Nat) (p : Path) (e : E) (T : Index E) → length p ≤ d → Neat d T → Neat d (put p e T)
put-neat {E} zero    []          e leaf         l h                = tt , refl , refl
put-neat {E} zero    []          e (node _ x _) l (_ , hs)         = tt , hs
put-neat {E} (suc d) []          e leaf         l h                = tt , neat-leaf E d , neat-leaf E d
put-neat {E} (suc d) []          e (node _ x _) l (_ , hs)         = tt , hs
put-neat {E} (suc d) (false ∷ p) e leaf         l h                = some nothing (put p e leaf) leaf (inl (has p e leaf)) , put-neat d p e leaf l (neat-leaf E d) , neat-leaf E d
put-neat {E} (suc d) (false ∷ p) e (node a x b) l (_ , (hl , hr))  = some x (put p e a) b (inl (has p e a)) , put-neat d p e a l hl , hr
put-neat {E} (suc d) (true ∷ p)  e leaf         l h                = some nothing leaf (put p e leaf) (inr (has p e leaf)) , neat-leaf E d , put-neat d p e leaf l (neat-leaf E d)
put-neat {E} (suc d) (true ∷ p)  e (node a x b) l (_ , (hl , hr))  = some x a (put p e b) (inr (has p e b)) , hl , put-neat d p e b l hr

private
  first : (d : Nat) (a : Index E) (x : Maybe E) (b : Index E) → Neat d (node a x b) → 1 ≤ entries (node a x b)
  first zero    a x b (h , _) = h
  first (suc d) a x b (h , _) = h

trim-neat : (d : Nat) (x : Maybe E) (l r : Index E) → Neat d l → Neat d r → Neat (suc d) (trim x l r)
trim-neat d (just e) l              r              hl hr = tt , hl , hr
trim-neat d nothing  leaf           leaf           hl hr = tt
trim-neat d nothing  leaf           R@(node a x b) hl hr = some nothing leaf R (inr (first d a x b hr)) , hl , hr
trim-neat d nothing  L@(node a x b) r              hl hr = some nothing L r (inl (first d a x b hl)) , hl , hr

drop-neat : (d : Nat) (p : Path) (T : Index E) → Neat d T → Neat d (drop p T)
drop-neat d       []          leaf         h = h
drop-neat d       (_ ∷ _)     leaf         h = h
drop-neat zero    []          (node .leaf x .leaf) (_ , (refl , refl)) = tt
drop-neat zero    (false ∷ p) (node .leaf x .leaf) (h , (refl , refl)) = lone p x h
  where
  lone : (p : Path) (x : Maybe _) → 1 ≤ entries (node leaf x leaf) → Neat zero (trim x (drop p leaf) leaf)
  lone []      (just _) h = tt , refl , refl
  lone (_ ∷ _) (just _) h = tt , refl , refl
drop-neat zero    (true ∷ p)  (node .leaf x .leaf) (h , (refl , refl)) = lone p x h
  where
  lone : (p : Path) (x : Maybe _) → 1 ≤ entries (node leaf x leaf) → Neat zero (trim x leaf (drop p leaf))
  lone []      (just _) h = tt , refl , refl
  lone (_ ∷ _) (just _) h = tt , refl , refl
drop-neat (suc d) []          (node a x b) (_ , (hl , hr)) = trim-neat d nothing a b hl hr
drop-neat (suc d) (false ∷ p) (node a x b) (_ , (hl , hr)) = trim-neat d x (drop p a) b (drop-neat d p a hl) hr
drop-neat (suc d) (true ∷ p)  (node a x b) (_ , (hl , hr)) = trim-neat d x a (drop p b) hl (drop-neat d p b hr)

entries-each : (g : E → F) (T : Index E) → entries (each g T) ≡ entries T
entries-each g T = total-each (λ _ → 1) g T

each-neat : (d : Nat) (g : E → F) (T : Index E) → Neat d T → Neat d (each g T)
each-neat d       g leaf         h                          = tt
each-neat zero    g T@(node .leaf x .leaf) (h , (refl , refl)) = subst (1 ≤_) (sym (entries-each g T)) h , refl , refl
each-neat (suc d) g T@(node a x b) (h , (hl , hr))          = subst (1 ≤_) (sym (entries-each g T)) h , each-neat d g a hl , each-neat d g b hr

-- At most one path for each entry
nodes-few : (d : Nat) (T : Index E) → Neat d T → nodes T ≤ entries T * suc d
nodes-few d       leaf                 h                    = tt
nodes-few zero    T@(node .leaf x .leaf) (h , (refl , refl)) = subst (1 ≤_) (sym (times-one (entries T))) h
  where
  times-one : (n : Nat) → n * 1 ≡ n
  times-one zero    = refl
  times-one (suc n) = cong suc (times-one n)
nodes-few (suc d) T@(node a x b) (h , (hl , hr)) =
  ≤-trans (suc (nodes a + nodes b)) (entries T + entries T * suc d) (entries T * suc (suc d))
    (+-mono 1 (entries T) (nodes a + nodes b) (entries T * suc d) h
      (≤-trans (nodes a + nodes b) (entries a * suc d + entries b * suc d) (entries T * suc d)
        (+-mono (nodes a) (entries a * suc d) (nodes b) (entries b * suc d) (nodes-few d a hl) (nodes-few d b hr))
        (subst (_≤ entries T * suc d) (times-sum (entries a) (entries b) (suc d)) (times-mono (entries a + entries b) (entries T) (suc d) (more (of-maybe (λ _ → 1) x) (entries a + entries b))))))
    (reflexive (sym (times-suc (entries T) (suc d))))
  where
  times-sum : (m n k : Nat) → (m + n) * k ≡ m * k + n * k
  times-sum zero    n k = refl
  times-sum (suc m) n k = trans (cong (k +_) (times-sum m n k)) (sym (+-assoc k (m * k) (n * k)))
  times-mono : (m n k : Nat) → m ≤ n → m * k ≤ n * k
  times-mono zero    n       k l = tt
  times-mono (suc m) (suc n) k l = +-mono k k (m * k) (n * k) (≤-refl k) (times-mono m n k l)
  times-suc : (n k : Nat) → n * suc k ≡ n + n * k
  times-suc zero    k = refl
  times-suc (suc n) k = cong suc (trans (cong (k +_) (times-suc n k)) (trans (sym (+-assoc k n (n * k))) (trans (cong (_+ n * k) (+-comm k n)) (+-assoc n k (n * k)))))
