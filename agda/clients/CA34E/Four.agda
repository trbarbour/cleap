{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E: four finite sets that are closed under an operation of three arguments, from which any one
-- argument can be found again. Let x be in A, B and C, y in A, B and E, and z in A, C and E. If x isn't in
-- E, y not in C and z not in B, then the fourth element is in A and in none of the others: in B it would
-- bring z into B, and so on. With y and z fixed, different x have different fourth elements. So
--
-- * the elements of A alone are at least as many as those of A, B and C that aren't in E;
-- * the upper limit of CA33E's interval is the smallest of the four triples, always. The four terms for
--   the single members never give less. If one of the y and z above is missing, then a triple is the four
--   together, and that is the smallest one;
-- * so the interval forces 0 for all four only if a triple is empty.
module CA34E.Four where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-zero ; +-assoc ; +-comm ; more ; smaller ; smaller-fits ; smaller-greatest)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA15D.Rows using (map)
open import CA23S.Lists using (no-longer ; both-ways)
open import CA28P.Lists using (Listing ; united ; either-and-both)
open import CA30R.Ledger using (highest)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA33E.Interval
open import CA33E.Right using (module Interval)
open import CA33E.Tight using (Fits ; Between ; Above ; Below ; fits-between)
open import CA34E.Closed using (Closed)

------------------------------------------------------------------------
-- 1. Lists

private
  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  size-map : {A B : Set} (f : A → B) (xs : List A) → size (map f xs) ≡ size xs
  size-map f []       = refl
  size-map f (_ ∷ xs) = cong suc (size-map f xs)

  from-map : {A B : Set} (f : A → B) (xs : List A) {b : B} → b ∈ map f xs → Σ A λ a → (a ∈ xs) × (f a ≡ b)
  from-map f (x ∷ xs) (inl e) = x , inl refl , e
  from-map f (x ∷ xs) (inr m) = let a , k , e = from-map f xs m in a , inr k , e

  map-once : {A B : Set} → Discrete B → (f : A → B) → ((x y : A) → f x ≡ f y → x ≡ y) → (xs : List A) → Once xs → Once (map f xs)
  map-once d f i (x ∷ xs) o b (inl p) (inl q) = cong inl (unique d p q)
  map-once d f i (x ∷ xs) o b (inl p) (inr m) = let a , k , e = from-map f xs m in ⊥-elim (inl≢inr (o a (inl (i x a (trans p (sym e)))) (inr k)))
  map-once d f i (x ∷ xs) o b (inr m) (inl p) = let a , k , e = from-map f xs m in ⊥-elim (inl≢inr (o a (inl (i x a (trans p (sym e)))) (inr k)))
  map-once d f i (x ∷ xs) o b (inr m) (inr k) = cong inr (map-once d f i xs (λ a p q → inr-same (o a (inr p) (inr q))) b m k)

  -- The members of a list without a property
  others : {A : Set} (d : Discrete A) (P : A → Set) → ((a : A) → P a ⊎ (P a → ⊥)) → (xs : List A) → Once xs → Σ (List A) (Listing d (λ a → (a ∈ xs) × (P a → ⊥)))
  others d P known []       o = [] , (λ _ ()) , λ a → (λ ()) , λ { (() , _) }
  others {A} d P known (x ∷ xs) o = by (known x)
    where
    rec = others d P known xs (λ a p q → inr-same (o a (inr p) (inr q)))
    ys = fst rec
    old : (a : A) → a ∈ ys ⇔ ((a ∈ xs) × (P a → ⊥))
    old = snd (snd rec)
    by : P x ⊎ (P x → ⊥) → Σ (List A) (Listing d (λ a → (a ∈ (x ∷ xs)) × (P a → ⊥)))
    by (inl p) = ys , fst (snd rec) , λ a → (λ m → let k , n = fst (old a) m in inr k , n)
                                          , λ { (inl e , n) → ⊥-elim (n (subst P e p)) ; (inr k , n) → snd (old a) (k , n) }
    by (inr n) = x ∷ ys , once , λ a → (λ { (inl e) → inl e , subst (λ b → P b → ⊥) e n ; (inr m) → let k , l = fst (old a) m in inr k , l })
                                     , λ { (inl e , _) → inl e ; (inr k , l) → inr (snd (old a) (k , l)) }
      where
      once : Once (x ∷ ys)
      once a (inl p) (inl q) = cong inl (unique d p q)
      once a (inl p) (inr m) = ⊥-elim (inl≢inr (o a (inl p) (inr (fst (fst (old a) m)))))
      once a (inr m) (inl p) = ⊥-elim (inl≢inr (o a (inl p) (inr (fst (fst (old a) m)))))
      once a (inr m) (inr k) = cong inr (fst (snd rec) a m k)

  -- A member without the property, if there is one
  some-other : {A : Set} {P : A → Set} → ((a : A) → P a ⊎ (P a → ⊥)) → (xs : List A) → (Σ A λ a → (a ∈ xs) × (P a → ⊥)) ⊎ ((a : A) → a ∈ xs → P a)
  some-other known []       = inr λ _ ()
  some-other {A} {P} known (x ∷ xs) = by (known x) (some-other known xs)
    where
    by : P x ⊎ (P x → ⊥) → (Σ A λ a → (a ∈ xs) × (P a → ⊥)) ⊎ ((a : A) → a ∈ xs → P a) → (Σ A λ a → (a ∈ (x ∷ xs)) × (P a → ⊥)) ⊎ ((a : A) → a ∈ (x ∷ xs) → P a)
    by (inr n) _                 = inl (x , inl refl , n)
    by (inl p) (inl (a , m , n)) = inl (a , inr m , n)
    by (inl p) (inr all)         = inr λ { a (inl e) → subst P e p ; a (inr m) → all a m }

  member? : {A : Set} → Discrete A → (a : A) (xs : List A) → (a ∈ xs) ⊎ (a ∈ xs → ⊥)
  member? d a []       = inr λ ()
  member? d a (x ∷ xs) = by (d x a) (member? d a xs)
    where
    by : Dec (x ≡ a) → (a ∈ xs) ⊎ (a ∈ xs → ⊥) → (a ∈ (x ∷ xs)) ⊎ (a ∈ (x ∷ xs) → ⊥)
    by (yes e) _       = inl (inl e)
    by (no _)  (inl m) = inl (inr m)
    by (no n)  (inr o) = inr λ { (inl e) → n e ; (inr m) → o m }

------------------------------------------------------------------------
-- 2. The operation, and the four sets

record Laws {A : Set} (f : A → A → A → A) : Set where
  field
    first  : (x y z : A) → f y z (f x y z) ≡ x
    second : (x y z : A) → f x z (f x y z) ≡ y
    last   : (x y z : A) → f x y (f x y z) ≡ z

module Four {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
            (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
            (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x)
            (f : A → A → A → A) (laws : Laws f) (closed : (x : X) → Closed f (Shows x)) where

  open Laws laws
  open Interval d Shows listed meet meet-exact number number-right using (numbers ; fitting)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number ; three ; Any-of-three)

  shows? : (x : X) (a : A) → Shows x a ⊎ (Shows x a → ⊥)
  shows? x a = by (member? d a (fst (listed x)))
    where
    by : (a ∈ fst (listed x)) ⊎ (a ∈ fst (listed x) → ⊥) → Shows x a ⊎ (Shows x a → ⊥)
    by (inl m) = inl (fst (snd (snd (listed x)) a) m)
    by (inr n) = inr λ s → n (snd (snd (snd (listed x)) a) s)

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    shows : (x : X) (a : A) → a ∈ fst (listed x) ⇔ Shows x a
    shows x = snd (snd (listed x))

  -- A member a of the four, and the others b c e
  module _ (a b c e : X) where

    -- In a, and in none of the others
    Alone : A → Set
    Alone v = Shows a v × ((Shows b v → ⊥) × ((Shows c v → ⊥) × (Shows e v → ⊥)))

    -- An element of these three that isn't in the fourth
    Only : X → X → X → X → A → Set
    Only x y z w v = (Shows x v × (Shows y v × Shows z v)) × (Shows w v → ⊥)

    into-alone : (x y z : A) → Only a b c e x → Only a b e c y → Only a c e b z → Alone (f x y z)
    into-alone x y z ((xa , xb , xc) , xe) ((ya , yb , ye) , yc) ((za , zc , ze) , zb) =
        closed a x y z xa ya za
      , (λ w → zb (subst (Shows b) (last x y z) (closed b x y (f x y z) xb yb w)))
      , (λ w → yc (subst (Shows c) (second x y z) (closed c x z (f x y z) xc zc w)))
      , (λ w → xe (subst (Shows e) (first x y z) (closed e y z (f x y z) ye ze w)))

  -- Different elements go to different ones.
  injective : (y z x x′ : A) → f x y z ≡ f x′ y z → x ≡ x′
  injective y z x x′ e = trans (sym (first x y z)) (trans (cong (f y z) e) (first x′ y z))

  module _ (a b c e : X) where
    private
      ab = meet a b
      ac = meet a c
      ae = meet a e
      abc = meet ab c
      abe = meet ab e
      ace = meet ac e
      all = meet abc e

    pairs-of triples-of : Nat
    pairs-of   = number ab + (number ac + number ae)
    triples-of = number abc + (number abe + number ace)

    private
      three-of : (x y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows x v × (Shows y v × Shows z v)
      three-of x y z v s = let p , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) p in p , q , r

      to-three : (x y z : X) (v : A) → Shows x v → Shows y v → Shows z v → Shows (meet (meet x y) z) v
      to-three x y z v p q r = snd (meet-exact (meet x y) z v) (snd (meet-exact x y v) (p , q) , r)

      both : (x y z : X) (v : A) → Shows (meet (meet x y) (meet x z)) v ⇔ Shows (meet (meet x y) z) v
      both x y z v = (λ s → let l , r = fst (meet-exact _ _ v) s ; r = snd (fst (meet-exact x z v) r) in snd (meet-exact _ _ v) (l , r))
                   , λ s → let l , r = fst (meet-exact _ _ v) s ; p , _ = fst (meet-exact x y v) l in snd (meet-exact _ _ v) (l , snd (meet-exact x z v) (p , r))

    -- a's elements that some other member has, and the new ones, are different elements of a.
    counted-in : (y z : A) → Only a b c e a b e c y → Only a b c e a c e b z → pairs-of + number abc ≤ number a + triples-of
    counted-in y z hy hz = sums (number ab) (number ac) (number ae) (number abc) (number abe) (number ace) (number all) (number a) (size (fst U)) (size (fst N)) union most room
      where
      U = united d (fst V) (fst (listed ae)) (snd V) (snd (listed ae))
        where V = united d (fst (listed ab)) (fst (listed ac)) (snd (listed ab)) (snd (listed ac))
      N = others d (Shows e) (shows? e) (fst (listed abc)) (fst (snd (listed abc)))

      only : (x : A) → x ∈ fst N → Only a b c e a b c e x
      only x m = let k , n = fst (snd (snd N) x) m in three-of a b c x (fst (shows abc x) k) , n

      new = map (λ x → f x y z) (fst N)
      new-once : Once new
      new-once = map-once d (λ x → f x y z) (injective y z) (fst N) (fst (snd N))

      alone : (v : A) → v ∈ new → Alone a b c e v
      alone v m = let x , k , p = from-map (λ x → f x y z) (fst N) m in subst (Alone a b c e) p (into-alone a b c e x y z (only x k) hy hz)

      apart : (v : A) → Any-of-three ab ac ae v → v ∈ new → ⊥
      apart v (inl (inl s)) m = let _ , n , _ , _ = alone v m in n (snd (fst (meet-exact a b v) s))
      apart v (inl (inr s)) m = let _ , _ , n , _ = alone v m in n (snd (fst (meet-exact a c v) s))
      apart v (inr s)       m = let _ , _ , _ , n = alone v m in n (snd (fst (meet-exact a e v) s))

      in-a : (v : A) → Any-of-three ab ac ae v → Shows a v
      in-a v (inl (inl s)) = fst (fst (meet-exact a b v) s)
      in-a v (inl (inr s)) = fst (fst (meet-exact a c v) s)
      in-a v (inr s)       = fst (fst (meet-exact a e v) s)

      W : Σ (List A) (Listing d (λ v → Any-of-three ab ac ae v ⊎ (v ∈ new)))
      W = united d (fst U) new (snd U) (new-once , λ v → (λ m → m) , λ m → m)

      room : size (fst U) + size (fst N) ≤ number a
      room = subst (_≤ number a) (trans (sym (+-zero (size (fst W))))
               (trans (either-and-both d (fst U) new (fst W) [] (snd U) (new-once , λ v → (λ m → m) , λ m → m) (snd W) ((λ _ ()) , λ v → (λ ()) , λ (s , m) → ⊥-elim (apart v s m)))
                      (cong (size (fst U) +_) (size-map (λ x → f x y z) (fst N)))))
             (subst (size (fst W) ≤_) (counted a) (no-longer (fst W) (fst (listed a)) (fst (snd W)) λ v m → snd (shows a v) (inside v (fst (snd (snd W) v) m))))
        where
        inside : (v : A) → Any-of-three ab ac ae v ⊎ (v ∈ new) → Shows a v
        inside v (inl s) = in-a v s
        inside v (inr m) = fst (alone v m)

      most : number abc ≤ size (fst N) + number all
      most = subst (_≤ size (fst N) + number all) (counted abc) (subst (size (fst (listed abc)) ≤_) (trans (size-++ (fst N) (fst (listed all))) (cong (size (fst N) +_) (counted all)))
        (no-longer (fst (listed abc)) (fst N ++ fst (listed all)) (fst (snd (listed abc))) λ v m → place v m (shows? e v)))
        where
        place : (v : A) → v ∈ fst (listed abc) → Shows e v ⊎ (Shows e v → ⊥) → v ∈ (fst N ++ fst (listed all))
        place v m (inl s) = ∈-++ʳ (fst N) (snd (shows all v) (snd (meet-exact abc e v) (fst (shows abc v) m , s)))
        place v m (inr n) = ∈-++ˡ (fst N) (snd (snd (snd N) v) (m , n))

      union : size (fst U) + triples-of ≡ pairs-of + number all
      union = trans (cong (size (fst U) +_) (trans (sym (+-assoc (number abc) (number abe) (number ace))) (add (add (sym (same-number _ _ (both a b c))) (sym (same-number _ _ (both a b e)))) (sym (same-number _ _ (both a c e))))))
        (trans (three ab ac ae (fst U) (snd U)) (add (+-assoc (number ab) (number ac) (number ae)) (same-number _ _ every)))
        where
        add : {k l m n : Nat} → k ≡ l → m ≡ n → k + m ≡ l + n
        add refl refl = refl
        every : (v : A) → Shows (meet (meet ab ac) ae) v ⇔ Shows all v
        every v = (λ s → let l , r = fst (meet-exact _ _ v) s in snd (meet-exact abc e v) (fst (both a b c v) l , snd (fst (meet-exact a e v) r)))
                , λ s → let l , r = fst (meet-exact abc e v) s in snd (meet-exact _ _ v) (snd (both a b c v) l , snd (meet-exact a e v) (fst (three-of a b c v l) , r))

      sums : (ab ac ae abc abe ace q a u n : Nat) → u + (abc + (abe + ace)) ≡ (ab + (ac + ae)) + q → abc ≤ n + q → u + n ≤ a → (ab + (ac + ae)) + abc ≤ a + (abc + (abe + ace))
      sums ab ac ae abc abe ace q a u n h m r = ≤-trans (ps + abc) (ps + (n + q)) (a + ts) (+-mono ps ps abc (n + q) (≤-refl ps) m)
        (subst (_≤ a + ts) (trans (arrange (u ∷ n ∷ ts ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) (# 1 ⊕ (# 0 ⊕ # 2)) refl) (trans (cong (n +_) h) (arrange (n ∷ ps ∷ q ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)))
          (+-mono (u + n) a ts ts r (≤-refl ts)))
        where
        ps = ab + (ac + ae)
        ts = abc + (abe + ace)

    -- With nothing in all four, the elements of a alone are as many as those of each triple in a: this
    -- number and the pairs aren't more than a and its triples. Two of the triples must have an element.
    singleton : number all ≡ 0 → 1 ≤ number abe → 1 ≤ number ace → pairs-of + number abc ≤ number a + triples-of
    singleton none p q = counted-in (fst y) (fst z) (snd y) (snd z)
      where
      empty : (v : A) → Shows all v → ⊥
      empty v s = by (fst (listed all)) (snd (shows all v) s) (trans (counted all) none)
        where
        by : (xs : List A) → v ∈ xs → size xs ≡ 0 → ⊥
        by (_ ∷ _) _ ()
      element : (x : X) → 1 ≤ number x → Σ A (Shows x)
      element x l = by (fst (listed x)) (λ v m → fst (shows x v) m) (subst (1 ≤_) (sym (counted x)) l)
        where
        by : (xs : List A) → ((v : A) → v ∈ xs → Shows x v) → 1 ≤ size xs → Σ A (Shows x)
        by (v ∷ _) h _ = v , h v (inl refl)
      y : Σ A (Only a b c e a b e c)
      y = let v , s = element abe p ; h = three-of a b e v s in v , h , λ k → empty v (snd (meet-exact abc e v) (to-three a b c v (fst h) (fst (snd h)) k , snd (snd h)))
      z : Σ A (Only a b c e a c e b)
      z = let v , s = element ace q ; h = three-of a c e v s in v , h , λ k → empty v (snd (meet-exact abc e v) (to-three a b c v (fst h) k (fst (snd h)) , snd (snd h)))

    -- A number that no triple of a is below fits a too.
    room-for : (m : Nat) → m ≤ number abc → m ≤ number abe → m ≤ number ace → Below m (number a + triples-of , pairs-of)
    room-for m p q r = by (some-other (shows? c) (fst (listed abe))) (some-other (shows? b) (fst (listed ace)))
      where
      goal = pairs-of + m ≤ number a + triples-of
      up-to : (n : Nat) → m ≤ n → pairs-of + n ≤ number a + triples-of → goal
      up-to n l h = ≤-trans (pairs-of + m) (pairs-of + n) (number a + triples-of) (+-mono pairs-of pairs-of m n (≤-refl pairs-of) l) h
      -- A triple that is in all four
      missing : (x : X) → m ≤ number x → ((v : A) → v ∈ fst (listed x) → Shows all v) → goal
      missing x l h = up-to (number all) (≤-trans m (number x) (number all) l (subst (_≤ number all) (counted x) (subst (size (fst (listed x)) ≤_) (counted all)
        (no-longer (fst (listed x)) (fst (listed all)) (fst (snd (listed x))) λ v k → snd (shows all v) (h v k))))) (fst (snd (snd (snd (snd (snd (fitting a b c e)))))))
      by : (Σ A λ v → (v ∈ fst (listed abe)) × (Shows c v → ⊥)) ⊎ ((v : A) → v ∈ fst (listed abe) → Shows c v)
         → (Σ A λ v → (v ∈ fst (listed ace)) × (Shows b v → ⊥)) ⊎ ((v : A) → v ∈ fst (listed ace) → Shows b v) → goal
      by (inr h) _       = missing abe q λ v k → let x , y , z = three-of a b e v (fst (shows abe v) k) in snd (meet-exact abc e v) (to-three a b c v x y (h v k) , z)
      by (inl _) (inr h) = missing ace r λ v k → let x , y , z = three-of a c e v (fst (shows ace v) k) in snd (meet-exact abc e v) (to-three a b c v x (h v k) y , z)
      by (inl (y , k , n)) (inl (z , l , o)) = up-to (number abc) p (counted-in y z (three-of a b e y (fst (shows abe y) k) , n) (three-of a c e z (fst (shows ace z) l) , o))

  ----------------------------------------------------------------------
  -- 3. All four members, with the numbers in CA33E's order

  smallest-triple : Proper → Nat
  smallest-triple n = smaller (Proper.wxy n) (smaller (Proper.wxz n) (smaller (Proper.wyz n) (Proper.xyz n)))

  module _ (a b c e : X) where
    private
      n = numbers a b c e
      open Proper n
      m = smallest-triple n
      q = number (meet (meet (meet a b) c) e)

      m₁ : m ≤ wxy
      m₁ = fst (smaller-fits wxy _ m (≤-refl m))
      r₁ : m ≤ smaller wxz (smaller wyz xyz)
      r₁ = snd (smaller-fits wxy _ m (≤-refl m))
      m₂ : m ≤ wxz
      m₂ = fst (smaller-fits wxz _ m r₁)
      r₂ : m ≤ smaller wyz xyz
      r₂ = snd (smaller-fits wxz _ m r₁)
      m₃ : m ≤ wyz
      m₃ = fst (smaller-fits wyz xyz m r₂)
      m₄ : m ≤ xyz
      m₄ = snd (smaller-fits wyz xyz m r₂)

      swap : (x y : X) → number (meet x y) ≡ number (meet y x)
      swap x y = same-number _ _ λ v → turned x y v , turned y x v
        where
        turned : (x y : X) (v : A) → Shows (meet x y) v → Shows (meet y x) v
        turned x y v s = let p , r = fst (meet-exact x y v) s in snd (meet-exact y x v) (r , p)

      split : (x y z : X) (v : A) → Shows (meet (meet x y) z) v ⇔ (Shows x v × (Shows y v × Shows z v))
      split x y z v = (λ s → let p , r = fst (meet-exact _ _ v) s ; p , k = fst (meet-exact x y v) p in p , k , r) , λ (p , k , r) → snd (meet-exact _ _ v) (snd (meet-exact x y v) (p , k) , r)

      swap-first : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet y x) z)
      swap-first x y z = same-number _ _ λ v → (λ s → let p , k , r = fst (split x y z v) s in snd (split y x z v) (k , p , r)) , λ s → let p , k , r = fst (split y x z v) s in snd (split x y z v) (k , p , r)

      to-end : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet y z) x)
      to-end x y z = same-number _ _ λ v → (λ s → let p , k , r = fst (split x y z v) s in snd (split y z x v) (k , r , p)) , λ s → let p , k , r = fst (split y z x v) s in snd (split x y z v) (r , p , k)

      side : {s p₁ p₂ p₃ t₁ t₂ t₃ p₁′ p₂′ p₃′ t₁′ t₂′ t₃′ : Nat} → p₁ ≡ p₁′ → p₂ ≡ p₂′ → p₃ ≡ p₃′ → t₁ ≡ t₁′ → t₂ ≡ t₂′ → t₃ ≡ t₃′ →
             (m ≤ t₁ → m ≤ t₂ → m ≤ t₃ → Below m (s + (t₁ + (t₂ + t₃)) , p₁ + (p₂ + p₃))) → m ≤ t₁′ → m ≤ t₂′ → m ≤ t₃′ → Below m (s + (t₁′ + (t₂′ + t₃′)) , p₁′ + (p₂′ + p₃′))
      side refl refl refl refl refl refl h = h

      up : (s p : Nat) → Above q (s , p) → Above m (s , p)
      up s p h = ≤-trans s (p + q) (p + m) h (+-mono p p q m (≤-refl p) below)
        where
        below : q ≤ m
        below = let _ , l₁ , l₂ , l₃ , l₄ , _ = fitting a b c e in smaller-greatest _ _ q l₁ (smaller-greatest _ _ q l₂ (smaller-greatest _ _ q l₃ l₄))

    -- The smallest triple satisfies the fourteen inequalities too.
    smallest-fits : Fits n m
    smallest-fits = let (u₁ , u₂ , u₃ , u₄ , u₅ , u₆ , _) , _ = fitting a b c e in
      (up (wxy + wxz) wx u₁ , up (wxy + wyz) wy u₂ , up (wxz + wyz) wz u₃ , up (wxy + xyz) xy u₄ , up (wxz + xyz) xz u₅ , up (wyz + xyz) yz u₆ , tt)
      , m₁ , m₂ , m₃ , m₄
      , room-for a b c e m m₁ m₂ m₃
      , side {s = x} (swap b a) (refl {x = xy}) (refl {x = xz}) (swap-first b a c) (swap-first b a e) refl (room-for b a c e m) m₁ m₂ m₄
      , side {s = y} (swap c a) (swap c b) refl (to-end c a b) (swap-first c a e) (swap-first c b e) (room-for c a b e m) m₁ m₃ m₄
      , side {s = z} (swap e a) (swap e b) (swap e c) (to-end e a b) (to-end e a c) (to-end e b c) (room-for e a b c m) m₂ m₃ m₄
      , tt

    -- So the upper limit is the smallest triple.
    upper-limit : highest (four-limits n) ≡ m
    upper-limit = both-ways (highest (four-limits n)) m (below-triples n) (snd (fits-between n m smallest-fits))
      where
      below-triples : (n : Proper) → highest (four-limits n) ≤ smallest-triple n
      below-triples n = let h = highest (four-limits n)
                            l₁ , h₁ = smaller-fits (Proper.wxy n) _ h (≤-refl h)
                            l₂ , h₂ = smaller-fits (Proper.wxz n) _ h h₁
                            l₃ , h₃ = smaller-fits (Proper.wyz n) _ h h₂
                            l₄ , _  = smaller-fits (Proper.xyz n) _ h h₃
                        in smaller-greatest _ _ h l₁ (smaller-greatest _ _ h l₂ (smaller-greatest _ _ h l₃ l₄))

    -- If each triple has an element, the interval doesn't end at 0. So numbers alone never show that nothing
    -- is in all four.
    zero-open : 1 ≤ wxy → 1 ≤ wxz → 1 ≤ wyz → 1 ≤ xyz → 1 ≤ highest (four-limits n)
    zero-open p r s t = subst (1 ≤_) (sym upper-limit) (smaller-greatest wxy (smaller wxz (smaller wyz xyz)) 1 p (smaller-greatest wxz (smaller wyz xyz) 1 r (smaller-greatest wyz xyz 1 s t)))
