{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R: two facts about closed sets that CA34E doesn't have. The sets are finite, and closed under an
-- operation of three arguments from which each argument can be found again, as in CA34E.Four.
--
-- * Two triples in one pair that together are more than the pair: then one of them is the whole pair, and the
--   other one is what all four share (`whole-pair`). For a closed set that lacks an element of the pair leaves
--   out at least as many as it has.
-- * CA34E shows that a set has room for its triples if nothing is in all four. If something is, it has room
--   too, unless one triple is a whole pair (`room`). So the test for 0 is passed whether or not 0 is right.
module CA34R.Room where

open import Kics.Base
open import Kics.Bag using (Discrete ; unique ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-zero ; +-assoc ; +-comm ; more ; never)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA15D.Rows using (map)
open import CA23S.Lists using (no-longer ; both-ways)
open import CA28P.Lists using (Listing ; united ; either-and-both)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA34E.Closed using (Closed)
open import CA34E.Four using (Laws ; module Four)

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

  some-other : {A : Set} {P : A → Set} → ((a : A) → P a ⊎ (P a → ⊥)) → (xs : List A) → (Σ A λ a → (a ∈ xs) × (P a → ⊥)) ⊎ ((a : A) → a ∈ xs → P a)
  some-other known []       = inr λ _ ()
  some-other {A} {P} known (x ∷ xs) = by (known x) (some-other known xs)
    where
    by : P x ⊎ (P x → ⊥) → (Σ A λ a → (a ∈ xs) × (P a → ⊥)) ⊎ ((a : A) → a ∈ xs → P a) → (Σ A λ a → (a ∈ (x ∷ xs)) × (P a → ⊥)) ⊎ ((a : A) → a ∈ (x ∷ xs) → P a)
    by (inr n) _                 = inl (x , inl refl , n)
    by (inl p) (inl (a , m , n)) = inl (a , inr m , n)
    by (inl p) (inr all)         = inr λ { a (inl e) → subst P e p ; a (inr m) → all a m }

module Rooms {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
             (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
             (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x)
             (f : A → A → A → A) (laws : Laws f) (closed : (x : X) → Closed f (Shows x)) where

  open Laws laws
  open Numbers d Shows listed meet meet-exact number number-right using (same-number ; three ; Any-of-three)
  open Four d Shows listed meet meet-exact number number-right f laws closed using (shows? ; Alone ; pairs-of ; triples-of ; injective ; singleton)

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    shows : (x : X) (a : A) → a ∈ fst (listed x) ⇔ Shows x a
    shows x = snd (snd (listed x))

    fewer : (x y : X) → ((v : A) → Shows x v → Shows y v) → number x ≤ number y
    fewer x y h = subst (_≤ number y) (counted x) (subst (size (fst (listed x)) ≤_) (counted y)
      (no-longer (fst (listed x)) (fst (listed y)) (fst (snd (listed x))) λ v m → snd (shows y v) (h v (fst (shows x v) m))))

    element : (x : X) → 1 ≤ number x → Σ A (Shows x)
    element x l = by (fst (listed x)) (λ v m → fst (shows x v) m) (subst (1 ≤_) (sym (counted x)) l)
      where
      by : (xs : List A) → ((v : A) → v ∈ xs → Shows x v) → 1 ≤ size xs → Σ A (Shows x)
      by (v ∷ _) h _ = v , h v (inl refl)

    -- Is something of p not in c? If not, the two share all of p.
    lacks : (p c : X) → (Σ A λ v → Shows p v × (Shows c v → ⊥)) ⊎ (number p ≤ number (meet p c))
    lacks p c = by (some-other (shows? c) (fst (listed p)))
      where
      by : _ → (Σ A λ v → Shows p v × (Shows c v → ⊥)) ⊎ (number p ≤ number (meet p c))
      by (inl (v , m , n)) = inl (v , fst (shows p v) m , n)
      by (inr h)           = inr (fewer p (meet p c) λ v s → snd (meet-exact p c v) (s , h v (snd (shows p v) s)))

  ----------------------------------------------------------------------
  -- 2. Two triples in one pair

  -- If p has an element that isn't in c, then at least half of p isn't.
  half : (p c : X) → (Σ A λ v → Shows p v × (Shows c v → ⊥)) → number (meet p c) + number (meet p c) ≤ number p
  half p c (y , yp , yc) = by (fst (listed (meet p c))) refl
    where
    us = fst (listed (meet p c))
    by : (vs : List A) → us ≡ vs → number (meet p c) + number (meet p c) ≤ number p
    by []      e = subst (λ n → n + n ≤ number p) (trans (cong size (sym e)) (counted (meet p c))) tt
    by (x ∷ _) e = subst (_≤ number p) (cong₂ (counted (meet p c)) (trans (size-map g us) (counted (meet p c))))
      (subst (size us + size (map g us) ≤_) (counted p) (subst (_≤ size (fst (listed p))) (size-++ us (map g us)) (no-longer (us ++ map g us) (fst (listed p)) once λ v m → snd (shows p v) (inside v (∈-++⁻ us m)))))
      where
      cong₂ : {a b k l : Nat} → a ≡ b → k ≡ l → a + k ≡ b + l
      cong₂ refl refl = refl
      sx : Shows p x × Shows c x
      sx = fst (meet-exact p c x) (fst (shows (meet p c) x) (subst (x ∈_) (sym e) (inl refl)))
      g : A → A
      g u = f u x y
      outside : (v : A) → v ∈ map g us → Shows p v × (Shows c v → ⊥)
      outside v m = let u , k , h = from-map g us m
                        up , uc = fst (meet-exact p c u) (fst (shows (meet p c) u) k)
                    in subst (λ v → Shows p v × (Shows c v → ⊥)) h (closed p u x y up (fst sx) yp , λ w → yc (subst (Shows c) (last u x y) (closed c u x (f u x y) uc (snd sx) w)))
      inside : (v : A) → (v ∈ us) ⊎ (v ∈ map g us) → Shows p v
      inside v (inl m) = fst (fst (meet-exact p c v) (fst (shows (meet p c) v) m))
      inside v (inr m) = fst (outside v m)
      once : Once (us ++ map g us)
      once = apart us (map g us) (fst (snd (listed (meet p c)))) (map-once d g (injective x y) us (fst (snd (listed (meet p c)))))
               λ v m k → snd (outside v k) (snd (fst (meet-exact p c v) (fst (shows (meet p c) v) m)))
        where
        apart : (xs ys : List A) → Once xs → Once ys → ((v : A) → v ∈ xs → v ∈ ys → ⊥) → Once (xs ++ ys)
        apart []       ys o u n = u
        apart (x ∷ xs) ys o u n a p q = both p q
          where
          rest = apart xs ys (λ a k l → inr-same (o a (inr k) (inr l))) u (λ v m → n v (inr m))
          not-later : x ≡ a → a ∈ (xs ++ ys) → ⊥
          not-later e m = at (∈-++⁻ xs m)
            where
            at : (a ∈ xs) ⊎ (a ∈ ys) → ⊥
            at (inl k) = inl≢inr (o a (inl e) (inr k))
            at (inr k) = n a (inl e) k
          both : (p q : a ∈ (x ∷ (xs ++ ys))) → p ≡ q
          both (inl p) (inl q) = cong inl (unique d p q)
          both (inl p) (inr m) = ⊥-elim (not-later p m)
          both (inr m) (inl p) = ⊥-elim (not-later p m)
          both (inr m) (inr k) = cong inr (rest a m k)

  -- Then one triple is the whole pair, and all four share the other one.
  whole-pair : (p c e : X) → suc (number p) ≤ number (meet p c) + number (meet p e) →
               ((number (meet p c) ≡ number p) × (number (meet (meet p c) e) ≡ number (meet p e))) ⊎ ((number (meet p e) ≡ number p) × (number (meet (meet p c) e) ≡ number (meet p c)))
  whole-pair p c e h = by (lacks p c) (lacks p e)
    where
    Q = meet (meet p c) e
    in-p : (x : X) → number (meet p x) ≤ number p
    in-p x = fewer (meet p x) p λ v s → fst (fst (meet-exact p x v) s)
    -- If all of p is in x
    all-of : (x : X) → number p ≤ number (meet p x) → (v : A) → Shows p v → Shows x v
    all-of x l v s = at (shows? x v)
      where
      at : Shows x v ⊎ (Shows x v → ⊥) → Shows x v
      at (inl k) = k
      at (inr n) = ⊥-elim (less (half p x (v , s , n)))
        where
        k = number (meet p x)
        -- Half of p isn't all of p, unless p is empty.
        less : k + k ≤ number p → ⊥
        less m = one (≤-trans (k + k) (number p) k m l) (≤-trans 1 (number p) k (some s) l)
          where
          some : Shows p v → 1 ≤ number p
          some s = subst (1 ≤_) (counted p) (at-least (fst (listed p)) (snd (shows p v) s))
            where
            at-least : (xs : List A) → v ∈ xs → 1 ≤ size xs
            at-least (_ ∷ _) _ = tt
          one : k + k ≤ k → 1 ≤ k → ⊥
          one a b = never k (≤-trans (suc k) (k + k) k (+-mono 1 k k k b (≤-refl k)) a)
    by : (Σ A λ v → Shows p v × (Shows c v → ⊥)) ⊎ (number p ≤ number (meet p c)) → (Σ A λ v → Shows p v × (Shows e v → ⊥)) ⊎ (number p ≤ number (meet p e)) → _
    by (inr l) _ = inl (both-ways (number (meet p c)) (number p) (in-p c) l , same-number Q (meet p e) λ v →
        (λ s → let q , r = fst (meet-exact _ _ v) s in snd (meet-exact p e v) (fst (fst (meet-exact p c v) q) , r))
      , λ s → let q , r = fst (meet-exact p e v) s in snd (meet-exact _ _ v) (snd (meet-exact p c v) (q , all-of c l v q) , r))
    by (inl _) (inr l) = inr (both-ways (number (meet p e)) (number p) (in-p e) l , same-number Q (meet p c) λ v →
        (λ s → fst (fst (meet-exact _ _ v) s)) , λ s → snd (meet-exact _ _ v) (s , all-of e l v (fst (fst (meet-exact p c v) s))))
    by (inl y) (inl z) = ⊥-elim (never (number p) (≤-trans (suc (number p)) (number (meet p c) + number (meet p e)) (number p) h (halves (number (meet p c)) (number (meet p e)) (number p) (half p c y) (half p e z))))
      where
      halves : (k l p : Nat) → k + k ≤ p → l + l ≤ p → k + l ≤ p
      halves k l p a b = at (order k l)
        where
        order : (k l : Nat) → (k ≤ l) ⊎ (l ≤ k)
        order zero    l       = inl tt
        order (suc k) zero    = inr tt
        order (suc k) (suc l) = order k l
        at : (k ≤ l) ⊎ (l ≤ k) → k + l ≤ p
        at (inl m) = ≤-trans (k + l) (l + l) p (+-mono k l l l m (≤-refl l)) b
        at (inr m) = ≤-trans (k + l) (k + k) p (+-mono k k l k (≤-refl k) m) a

  ----------------------------------------------------------------------
  -- 3. Room for a triple

  module _ (a b c e : X) where
    private
      ab = meet a b
      ac = meet a c
      ae = meet a e
      abc = meet ab c
      abe = meet ab e
      ace = meet ac e
      all = meet abc e

      three-of : (x y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows x v × (Shows y v × Shows z v)
      three-of x y z v s = let p , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) p in p , q , r

      to-three : (x y z : X) (v : A) → Shows x v → Shows y v → Shows z v → Shows (meet (meet x y) z) v
      to-three x y z v p q r = snd (meet-exact (meet x y) z v) (snd (meet-exact x y v) (p , q) , r)

      both : (x y z : X) (v : A) → Shows (meet (meet x y) (meet x z)) v ⇔ Shows (meet (meet x y) z) v
      both x y z v = (λ s → let l , r = fst (meet-exact _ _ v) s ; r = snd (fst (meet-exact x z v) r) in snd (meet-exact _ _ v) (l , r))
                   , λ s → let l , r = fst (meet-exact _ _ v) s ; p , _ = fst (meet-exact x y v) l in snd (meet-exact _ _ v) (l , snd (meet-exact x z v) (p , r))

    Room : Set
    Room = pairs-of a b c e + number abc ≤ number a + triples-of a b c e

    -- Any way to send the elements of a, b and c that aren't in e to elements of a alone gives room.
    counted-in : (g : A → A) → ((x y : A) → g x ≡ g y → x ≡ y) → ((x : A) → Shows abc x → (Shows e x → ⊥) → Alone a b c e (g x)) → Room
    counted-in g i into = sums (number ab) (number ac) (number ae) (number abc) (number abe) (number ace) (number all) (number a) (size (fst U)) (size (fst N)) union most room′
      where
      U = united d (fst V) (fst (listed ae)) (snd V) (snd (listed ae))
        where V = united d (fst (listed ab)) (fst (listed ac)) (snd (listed ab)) (snd (listed ac))
      N = others d (Shows e) (shows? e) (fst (listed abc)) (fst (snd (listed abc)))
      new = map g (fst N)
      new-lists : Listing d (_∈ new) new
      new-lists = map-once d g i (fst N) (fst (snd N)) , λ v → (λ m → m) , λ m → m

      alone : (v : A) → v ∈ new → Alone a b c e v
      alone v m = let x , k , p = from-map g (fst N) m ; k , n = fst (snd (snd N) x) k in subst (Alone a b c e) p (into x (fst (shows abc x) k) n)

      apart : (v : A) → Any-of-three ab ac ae v → v ∈ new → ⊥
      apart v (inl (inl s)) m = let _ , n , _ , _ = alone v m in n (snd (fst (meet-exact a b v) s))
      apart v (inl (inr s)) m = let _ , _ , n , _ = alone v m in n (snd (fst (meet-exact a c v) s))
      apart v (inr s)       m = let _ , _ , _ , n = alone v m in n (snd (fst (meet-exact a e v) s))

      W : Σ (List A) (Listing d (λ v → Any-of-three ab ac ae v ⊎ (v ∈ new)))
      W = united d (fst U) new (snd U) new-lists

      inside : (v : A) → Any-of-three ab ac ae v ⊎ (v ∈ new) → Shows a v
      inside v (inl (inl (inl s))) = fst (fst (meet-exact a b v) s)
      inside v (inl (inl (inr s))) = fst (fst (meet-exact a c v) s)
      inside v (inl (inr s))       = fst (fst (meet-exact a e v) s)
      inside v (inr m)             = fst (alone v m)

      room′ : size (fst U) + size (fst N) ≤ number a
      room′ = subst (_≤ number a) (trans (sym (+-zero (size (fst W))))
               (trans (either-and-both d (fst U) new (fst W) [] (snd U) new-lists (snd W) ((λ _ ()) , λ v → (λ ()) , λ (s , m) → ⊥-elim (apart v s m)))
                      (cong (size (fst U) +_) (size-map g (fst N)))))
             (subst (size (fst W) ≤_) (counted a) (no-longer (fst W) (fst (listed a)) (fst (snd W)) λ v m → snd (shows a v) (inside v (fst (snd (snd W) v) m))))

      most : number abc ≤ size (fst N) + number all
      most = subst (_≤ size (fst N) + number all) (counted abc) (subst (size (fst (listed abc)) ≤_) (trans (size-++ (fst N) (fst (listed all))) (cong (size (fst N) +_) (counted all)))
        (no-longer (fst (listed abc)) (fst N ++ fst (listed all)) (fst (snd (listed abc))) λ v m → place v m (shows? e v)))
        where
        place : (v : A) → v ∈ fst (listed abc) → Shows e v ⊎ (Shows e v → ⊥) → v ∈ (fst N ++ fst (listed all))
        place v m (inl s) = ∈-++ʳ (fst N) (snd (shows all v) (snd (meet-exact abc e v) (fst (shows abc v) m , s)))
        place v m (inr n) = ∈-++ˡ (fst N) (snd (snd (snd N) v) (m , n))

      union : size (fst U) + triples-of a b c e ≡ pairs-of a b c e + number all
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

    -- An element of all four, and one of a and e that is neither in b nor in c
    from-common : (o w : A) → Shows all o → Shows a w × (Shows e w × ((Shows b w → ⊥) × (Shows c w → ⊥))) → Room
    from-common o w s (wa , we , wb , wc) = counted-in (λ x → f x o w) (injective o w) into
      where
      oe = snd (fst (meet-exact abc e o) s)
      oabc = three-of a b c o (fst (fst (meet-exact abc e o) s))
      into : (x : A) → Shows abc x → (Shows e x → ⊥) → Alone a b c e (f x o w)
      into x p n = let xa , xb , xc = three-of a b c x p ; oa , ob , oc = oabc in
          closed a x o w xa oa wa
        , (λ h → wb (subst (Shows b) (last x o w) (closed b x o (f x o w) xb ob h)))
        , (λ h → wc (subst (Shows c) (last x o w) (closed c x o (f x o w) xc oc h)))
        , (λ h → n (subst (Shows e) (first x o w) (closed e o w (f x o w) oe we h)))

    -- There is one, if neither triple in the pair of a and e is the whole pair.
    neither : (o : A) → Shows all o → (Σ A λ y → Shows ae y × (Shows b y → ⊥)) → (Σ A λ z → Shows ae z × (Shows c z → ⊥)) →
              Σ A λ w → Shows a w × (Shows e w × ((Shows b w → ⊥) × (Shows c w → ⊥)))
    neither o s (y , yp , yb) (z , zp , zc) = by (shows? c y) (shows? b z)
      where
      ya = fst (fst (meet-exact a e y) yp)
      ye = snd (fst (meet-exact a e y) yp)
      za = fst (fst (meet-exact a e z) zp)
      ze = snd (fst (meet-exact a e z) zp)
      oe = snd (fst (meet-exact abc e o) s)
      oabc = three-of a b c o (fst (fst (meet-exact abc e o) s))
      by : Shows c y ⊎ (Shows c y → ⊥) → Shows b z ⊎ (Shows b z → ⊥) → Σ A λ w → Shows a w × (Shows e w × ((Shows b w → ⊥) × (Shows c w → ⊥)))
      by (inr n)  _        = y , ya , ye , yb , n
      by (inl _)  (inr n)  = z , za , ze , n , zc
      by (inl yc) (inl zb) = f o y z , closed a o y z (fst oabc) ya za , closed e o y z oe ye ze
        , (λ h → yb (subst (Shows b) (second o y z) (closed b o z (f o y z) (fst (snd oabc)) zb h)))
        , (λ h → zc (subst (Shows c) (last o y z) (closed c o y (f o y z) (snd (snd oabc)) yc h)))

    -- So a has room if the two triples in the pair of a and e have an element, and fit into this pair together.
    room : 1 ≤ number abe → 1 ≤ number ace → number abe + number ace ≤ number ae → Room
    room p q l = by (number all) refl
      where
      swapped : (x : X) → number (meet ae x) ≡ number (meet (meet a x) e)
      swapped x = same-number _ _ λ v → (λ s → let p , q , r = three-of a e x v s in to-three a x e v p r q) , λ s → let p , q , r = three-of a x e v s in to-three a e x v p r q
      part : (x : X) → suc (number (meet (meet a x) e)) ≤ number ae → Σ A λ y → Shows ae y × (Shows x y → ⊥)
      part x m = at (lacks ae x)
        where
        at : (Σ A λ y → Shows ae y × (Shows x y → ⊥)) ⊎ (number ae ≤ number (meet ae x)) → Σ A λ y → Shows ae y × (Shows x y → ⊥)
        at (inl y) = y
        at (inr k) = ⊥-elim (never (number (meet (meet a x) e)) (≤-trans (suc (number (meet (meet a x) e))) (number ae) (number (meet (meet a x) e)) m (subst (number ae ≤_) (swapped x) k)))
      by : (n : Nat) → number all ≡ n → Room
      by zero    e₀ = singleton a b c e e₀ p q
      by (suc n) e₁ = from-common (fst o) (fst w) (snd o) (snd w)
        where
        o = element all (subst (1 ≤_) (sym e₁) tt)
        w = neither (fst o) (snd o)
              (part b (≤-trans (suc (number abe)) (number abe + number ace) (number ae) (subst (_≤ number abe + number ace) (+-comm (number abe) 1) (+-mono (number abe) (number abe) 1 (number ace) (≤-refl (number abe)) q)) l))
              (part c (≤-trans (suc (number ace)) (number abe + number ace) (number ae) (+-mono 1 (number abe) (number ace) (number ace) p (≤-refl (number ace))) l))
