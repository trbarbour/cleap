{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27F, the theorems. The joint block shows the tuples that both blocks show, and no
-- others. Any list of the tuples of either block, each once, has the computed length. So the
-- two numbers of the blocks are together the numbers of the union and the intersection.
module CA27F.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; sym ; trans ; cong ; subst)
open import CA13H.Language using (Val ; Var ; look ; Atom ; _is_ ; _≐_ ; _≢_ ; Sat ; Problem ; All ; _⇔_)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (Once ; size ; size-same ; inl≢inr ; inr-same ; val-discrete)
open import CA15D.Exact using (rest)
open import CA15D.Rows using (map)
open import CA18C.Exact using (beside ; top-part ; top-beside ; look-top)
open import CA19D.Counts using (look-skip)
open import CA19D.Spec using (rename)
open import CA21J.Exact using (no-repeat)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (free-classes ; power)
open import CA24K.Exact using (Attainable ; free ; free-tuples ; free-exact ; free-number ; none-left)
open import CA27F.Union

private variable
  A : Set
  j : Nat

-- The block shows this tuple: some row of all its names satisfies its conditions and has it.
Shows : Block j → Val j → Set
Shows {j} (block w s ds) v = Attainable w j s ds v

------------------------------------------------------------------------
-- 1. Conditions and selections about moved names

private
  pair : {v v′ : Val j} {b b′ : Bool} → v ≡ v′ → b ≡ b′ → _≡_ {A = Val (suc j)} (v , b) (v′ , b′)
  pair refl refl = refl

  first : {v v′ : Val j} {b b′ : Bool} → _≡_ {A = Val (suc j)} (v , b) (v′ , b′) → v ≡ v′
  first {j} e = cong (λ (p : Val (suc j)) → fst p) e

  second : {v v′ : Val j} {b b′ : Bool} → _≡_ {A = Val (suc j)} (v , b) (v′ , b′) → b ≡ b′
  second {j} e = cong (λ (p : Val (suc j)) → snd p) e

module _ {w w′ : Nat} (f : Var w → Var w′) (ψ : Val w′) (θ : Val w) (h : (x : Var w) → look w′ ψ (f x) ≡ look w θ x) where

  sat-moved : (c : Atom w) → Sat w′ ψ (rename f c) ⇔ Sat w θ c
  sat-moved (x is b) = (λ e → trans (sym (h x)) e) , λ e → trans (h x) e
  sat-moved (x ≐ y)  = (λ e → trans (sym (h x)) (trans e (h y))) , λ e → trans (h x) (trans e (sym (h y)))
  sat-moved (x ≢ y)  = (λ n e → n (trans (h x) (trans e (sym (h y))))) , λ n e → n (trans (sym (h x)) (trans e (h y)))

  all-moved : (ds : Problem w) → All w′ ψ (map (rename f) ds) ⇔ All w θ ds
  all-moved []       = (λ _ → tt) , λ _ → tt
  all-moved (c ∷ ds) = (λ (a , as) → fst (sat-moved c) a , fst (all-moved ds) as) , λ (a , as) → snd (sat-moved c) a , snd (all-moved ds) as

  picked-moved : (j : Nat) (s : Selection w j) → picked w′ j (moved f j s) ψ ≡ picked w j s θ
  picked-moved zero    s       = refl
  picked-moved (suc j) (s , x) = pair (picked-moved j s) (h x)

all-++ : (w : Nat) (θ : Val w) (cs ds : Problem w) → All w θ (cs ++ ds) ⇔ (All w θ cs × All w θ ds)
all-++ w θ []       ds = (λ a → tt , a) , snd
all-++ w θ (c ∷ cs) ds = (λ (a , as) → let l , r = fst (all-++ w θ cs ds) as in (a , l) , r) , λ ((a , l) , r) → a , snd (all-++ w θ cs ds) (l , r)

-- The equations say that the two selections show the same.
equal : (w j : Nat) (s t : Selection w j) (θ : Val w) → All w θ (equations w j s t) ⇔ (picked w j s θ ≡ picked w j t θ)
equal w zero    s       t       θ = (λ _ → refl) , λ _ → tt
equal w (suc j) (s , x) (t , y) θ = (λ (e , es) → pair (fst (equal w j s t θ) es) e) , λ e → second e , snd (equal w j s t θ) (first e)

rest-beside : (n k : Nat) (v : Val k) (ω : Val n) → rest k n (beside n k v ω) ≡ ω
rest-beside n zero    v       ω = refl
rest-beside n (suc k) (v , b) ω = rest-beside n k v ω

------------------------------------------------------------------------
-- 2. The joint block shows what both show.

joint-exact : (a b : Block j) (v : Val j) → Shows (joint a b) v ⇔ (Shows a v × Shows b v)
joint-exact {j} (block w₁ s₁ ds₁) (block w₂ s₂ ds₂) v = apart , together
  where
  w  = w₂ + w₁
  l  = moved (older w₁ w₂) j s₁
  r  = moved (newer w₁ w₂) j s₂
  apart : Shows (joint (block w₁ s₁ ds₁) (block w₂ s₂ ds₂)) v → Attainable w₁ j s₁ ds₁ v × Attainable w₂ j s₂ ds₂ v
  apart (ψ , all , e) = (rest w₂ w₁ ψ , fst (all-moved _ ψ _ old ds₁) (fst both) , trans (sym (picked-moved _ ψ _ old j s₁)) e)
                      , (top-part w₁ w₂ ψ , fst (all-moved _ ψ _ new ds₂) (snd both) , trans (sym (picked-moved _ ψ _ new j s₂)) (trans (sym (fst (equal w j l r ψ) (fst parts))) e))
    where
    old = look-skip w₂ ψ
    new = λ x → look-top w₁ w₂ x ψ
    parts = fst (all-++ w ψ (equations w j l r) _) all
    both  = fst (all-++ w ψ (map (rename (older w₁ w₂)) ds₁) _) (snd parts)
  together : Attainable w₁ j s₁ ds₁ v × Attainable w₂ j s₂ ds₂ v → Shows (joint (block w₁ s₁ ds₁) (block w₂ s₂ ds₂)) v
  together ((θ₁ , a₁ , e₁) , (θ₂ , a₂ , e₂)) = ψ
    , snd (all-++ w ψ (equations w j l r) _) (snd (equal w j l r ψ) (trans at-left (sym at-right)) , snd (all-++ w ψ (map (rename (older w₁ w₂)) ds₁) _) (snd (all-moved _ ψ θ₁ old ds₁) a₁ , snd (all-moved _ ψ θ₂ new ds₂) a₂))
    , at-left
    where
    ψ = beside w₁ w₂ θ₂ θ₁
    old : (x : Var w₁) → look w ψ (older w₁ w₂ x) ≡ look w₁ θ₁ x
    old x = trans (look-skip w₂ ψ x) (cong (λ θ → look w₁ θ x) (rest-beside w₁ w₂ θ₂ θ₁))
    new : (x : Var w₂) → look w ψ (newer w₁ w₂ x) ≡ look w₂ θ₂ x
    new x = trans (look-top w₁ w₂ x ψ) (cong (λ θ → look w₂ θ x) (top-beside w₁ w₂ θ₂ θ₁))
    at-left : picked w j l ψ ≡ v
    at-left = trans (picked-moved _ ψ θ₁ old j s₁) e₁
    at-right : picked w j r ψ ≡ v
    at-right = trans (picked-moved _ ψ θ₂ new j s₂) e₂

------------------------------------------------------------------------
-- 3. The numbers. `Lists` says that a list has exactly the tuples in question, each once.

Lists : (Val j → Set) → List (Val j) → Set
Lists {j} P xs = Once xs × ((v : Val j) → v ∈ xs ⇔ P v)

shown : Block j → List (Val j)
shown {j} (block w s ds) = free-tuples w j s ds

shown-lists : (a : Block j) → Lists (Shows a) (shown a)
shown-lists {j} (block w s ds) = no-repeat w 0 [] j s ds (free w ∷ []) , free-exact w j s ds

-- Any such list is as long as CA24K's number says.
tuples-right : (a : Block j) (xs : List (Val j)) → Lists (Shows a) xs → size xs ≡ tuples a
tuples-right {j} a@(block w s ds) xs (o , h) = trans (size-same xs (shown a) o (fst (shown-lists a)) (λ v m → snd (snd (shown-lists a) v) (fst (h v) m)) λ v m → snd (h v) (fst (snd (shown-lists a) v) m)) (trans (free-number w j s ds) (same-power (free-classes w j s ds)))
  where
  same-power-of : (c : Nat) → twice^ c ≡ power-of c
  same-power-of zero    = refl
  same-power-of (suc c) = cong (λ n → n + n) (same-power-of c)
  same-power : (c : Maybe Nat) → power c ≡ power-or-none c
  same-power nothing  = refl
  same-power (just c) = same-power-of c

private
  member? : Discrete A → (a : A) (xs : List A) → (a ∈ xs) ⊎ (a ∈ xs → ⊥)
  member? d a []       = inr λ ()
  member? d a (x ∷ xs) = by (d x a) (member? d a xs)
    where
    by : Dec (x ≡ a) → (a ∈ xs) ⊎ (a ∈ xs → ⊥) → (a ∈ (x ∷ xs)) ⊎ (a ∈ (x ∷ xs) → ⊥)
    by (yes e) _       = inl (inl e)
    by (no _)  (inl m) = inl (inr m)
    by (no n)  (inr o) = inr λ { (inl e) → n e ; (inr m) → o m }

  -- The second list parted: those that are in the first too, and the others
  record Parted (xs ys : List A) : Set where
    field
      common others : List A
      common-once   : Once common
      others-once   : Once others
      common-exact  : (a : A) → a ∈ common ⇔ ((a ∈ xs) × (a ∈ ys))
      others-exact  : (a : A) → a ∈ others ⇔ ((a ∈ xs → ⊥) × (a ∈ ys))
      in-all        : size others + size common ≡ size ys
  open Parted

  plus-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  plus-suc zero    n = refl
  plus-suc (suc m) n = cong suc (plus-suc m n)

  once-more : (d : Discrete A) (x : A) (xs : List A) → (x ∈ xs → ⊥) → Once xs → Once (x ∷ xs)
  once-more d x xs n o a (inl p) (inl q) = cong inl (unique d p q)
  once-more d x xs n o a (inl p) (inr m) = ⊥-elim (n (subst (_∈ xs) (sym p) m))
  once-more d x xs n o a (inr m) (inl p) = ⊥-elim (n (subst (_∈ xs) (sym p) m))
  once-more d x xs n o a (inr m) (inr k) = cong inr (o a m k)

  part : Discrete A → (xs ys : List A) → Once ys → Parted xs ys
  part d xs [] o = record { common = [] ; others = [] ; common-once = λ a () ; others-once = λ a () ; common-exact = λ a → (λ ()) , λ { (_ , ()) } ; others-exact = λ a → (λ ()) , λ { (_ , ()) } ; in-all = refl }
  part {A} d xs (y ∷ ys) o = by (member? d y xs)
    where
    p = part d xs ys (λ a k l → inr-same (o a (inr k) (inr l)))
    new : y ∈ ys → ⊥
    new m = inl≢inr (o y (inl refl) (inr m))
    by : (y ∈ xs) ⊎ (y ∈ xs → ⊥) → Parted xs (y ∷ ys)
    by (inl i) = record
      { common = y ∷ common p ; others = others p
      ; common-once = once-more d y (common p) (λ m → new (snd (fst (common-exact p y) m))) (common-once p) ; others-once = others-once p
      ; common-exact = λ a → (λ { (inl e) → subst (_∈ xs) e i , inl e ; (inr m) → let k , l = fst (common-exact p a) m in k , inr l })
                             , λ { (k , inl e) → inl e ; (k , inr l) → inr (snd (common-exact p a) (k , l)) }
      ; others-exact = λ a → (λ m → let k , l = fst (others-exact p a) m in k , inr l) , λ { (k , inl e) → ⊥-elim (k (subst (_∈ xs) e i)) ; (k , inr l) → snd (others-exact p a) (k , l) }
      ; in-all = trans (plus-suc (size (others p)) (size (common p))) (cong suc (in-all p)) }
    by (inr n) = record
      { common = common p ; others = y ∷ others p
      ; common-once = common-once p ; others-once = once-more d y (others p) (λ m → new (snd (fst (others-exact p y) m))) (others-once p)
      ; common-exact = λ a → (λ m → let k , l = fst (common-exact p a) m in k , inr l) , λ { (k , inl e) → ⊥-elim (n (subst (_∈ xs) (sym e) k)) ; (k , inr l) → snd (common-exact p a) (k , l) }
      ; others-exact = λ a → (λ { (inl e) → (λ k → n (subst (_∈ xs) (sym e) k)) , inl e ; (inr m) → let k , l = fst (others-exact p a) m in k , inr l })
                             , λ { (k , inl e) → inl e ; (k , inr l) → inr (snd (others-exact p a) (k , l)) }
      ; in-all = cong suc (in-all p) }

  once-both : (xs ys : List A) → Once xs → Once ys → ((a : A) → a ∈ xs → a ∈ ys → ⊥) → Discrete A → Once (xs ++ ys)
  once-both []       ys o u n d = u
  once-both (x ∷ xs) ys o u n d = once-more d x (xs ++ ys) (λ m → split (∈-++⁻ xs m))
    (once-both xs ys (λ a k l → inr-same (o a (inr k) (inr l))) u (λ a k → n a (inr k)) d)
    where
    split : (x ∈ xs) ⊎ (x ∈ ys) → ⊥
    split (inl m) = inl≢inr (o x (inl refl) (inr m))
    split (inr m) = n x (inl refl) m

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  plus-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  plus-assoc zero    b c = refl
  plus-assoc (suc a) b c = cong suc (plus-assoc a b c)

  plus-zero : (a : Nat) → a + 0 ≡ a
  plus-zero zero    = refl
  plus-zero (suc a) = cong suc (plus-zero a)

  taken-back : (m n : Nat) → (m + n) - n ≡ m
  taken-back m zero    = plus-zero m
  taken-back m (suc n) = trans (cong (_- suc n) (plus-suc m n)) (taken-back m n)

module _ (a b : Block j) where

  -- A list of the union: the tuples of the first block, and those of the second that are new
  private
    parts : Parted (shown a) (shown b)
    parts = part (val-discrete j) (shown a) (shown b) (fst (shown-lists b))

  union : List (Val j)
  union = shown a ++ others parts

  union-lists : Lists (λ v → Shows a v ⊎ Shows b v) union
  union-lists = once-both (shown a) (others parts) (fst (shown-lists a)) (others-once parts) (λ v k m → fst (fst (others-exact parts v) m) k) (val-discrete j)
    , λ v → (λ m → into v (∈-++⁻ (shown a) m)) , back v
    where
    into : (v : Val j) → (v ∈ shown a) ⊎ (v ∈ others parts) → Shows a v ⊎ Shows b v
    into v (inl m) = inl (fst (snd (shown-lists a) v) m)
    into v (inr m) = inr (fst (snd (shown-lists b) v) (snd (fst (others-exact parts v) m)))
    back : (v : Val j) → Shows a v ⊎ Shows b v → v ∈ union
    back v (inl h) = ∈-++ˡ (shown a) (snd (snd (shown-lists a) v) h)
    back v (inr h) = by (member? (val-discrete j) v (shown a))
      where
      by : (v ∈ shown a) ⊎ (v ∈ shown a → ⊥) → v ∈ union
      by (inl m) = ∈-++ˡ (shown a) m
      by (inr n) = ∈-++ʳ (shown a) (snd (others-exact parts v) (n , snd (snd (shown-lists b) v) h))

  private
    common-right : size (common parts) ≡ in-both a b
    common-right = tuples-right (joint a b) (common parts) (common-once parts , λ v →
        (λ m → let k , l = fst (common-exact parts v) m in snd (joint-exact a b v) (fst (snd (shown-lists a) v) k , fst (snd (shown-lists b) v) l))
      , λ h → let k , l = fst (joint-exact a b v) h in snd (common-exact parts v) (snd (snd (shown-lists a) v) k , snd (snd (shown-lists b) v) l))

  -- Union and intersection together are the two blocks together, for any list of the union.
  sum : (xs : List (Val j)) → Lists (λ v → Shows a v ⊎ Shows b v) xs → size xs + in-both a b ≡ tuples a + tuples b
  sum xs (o , h) = trans (cong (_+ in-both a b) same) (trans (cong₂ (size-++ (shown a) (others parts)) (sym common-right))
    (trans (plus-assoc (size (shown a)) _ _) (trans (cong (size (shown a) +_) (in-all parts)) (cong₂ (tuples-right a (shown a) (shown-lists a)) (tuples-right b (shown b) (shown-lists b))))))
    where
    cong₂ : {m m′ n n′ : Nat} → m ≡ m′ → n ≡ n′ → m + n ≡ m′ + n′
    cong₂ refl refl = refl
    same : size xs ≡ size union
    same = size-same xs union o (fst union-lists) (λ v m → snd (snd union-lists v) (fst (h v) m)) λ v m → snd (h v) (fst (snd union-lists v) m)

  -- So the length of any such list is the computed number.
  either-right : (xs : List (Val j)) → Lists (λ v → Shows a v ⊎ Shows b v) xs → size xs ≡ in-either a b
  either-right xs h = trans (sym (taken-back (size xs) (in-both a b))) (cong (_- in-both a b) (sum xs h))

  -- The number of the intersection, for any list of it
  both-right : (xs : List (Val j)) → Lists (λ v → Shows a v × Shows b v) xs → size xs ≡ in-both a b
  both-right xs (o , h) = tuples-right (joint a b) xs (o , λ v → (λ m → snd (joint-exact a b v) (fst (h v) m)) , λ s → snd (h v) (fst (joint-exact a b v) s))

  -- If the joint conditions contradict each other, the two blocks have no tuple in common, and
  -- the numbers may be added.
  disjoint : free-classes (names (joint a b)) j (selected (joint a b)) (says (joint a b)) ≡ nothing → (v : Val j) → Shows a v → Shows b v → ⊥
  disjoint e v h k = let θ , all , _ = snd (joint-exact a b v) (h , k) in none-left (names (joint a b)) j (selected (joint a b)) (says (joint a b)) e θ all
