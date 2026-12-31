{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, the theorems for members that each show finitely many things.
--
-- * The ledger of a region is sound for its members if the whole ledger is.
-- * The regions share nothing, so the numbers of their unions add up to the number of the whole union.
-- * That number is between the sums of the limits.

module CA36D.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose ; +-mono ; +-zero)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing ; either-and-both ; united)
open import CA29D.Exact using (empty-size) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger using (Ledger ; look ; thirds ; low ; high ; planned ; Limits ; lowest ; highest)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32P.Right using (module Finish)
open import CA32R.Combined using (many-bounds)
open import CA34H.Right using (module Certain)
open import CA35D.Right using (module Covering)
open import CA35D.Triples using (verdict ; closed-by)
open import CA36D.Regions
open import CA36D.Split

private variable
  A B : Set
  m n : Nat

private
  same-eq : (a b : Var n) → same a b ≡ true → b ≡ a
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

  each-each : (f : A → B) {C : Set} (g : B → C) (xs : Family A m) → each g (each f xs) ≡ each (λ x → g (f x)) xs
  each-each {m = zero}  f g _        = refl
  each-each {m = suc m} f g (xs , x) = cong (_, g (f x)) (each-each f g xs)

  each-same : (f g : A → B) → ((a : A) → f a ≡ g a) → (xs : Family A m) → each f xs ≡ each g xs
  each-same {m = zero}  f g h _        = refl
  each-same {m = suc m} f g h (xs , x) = trans (cong (_, f x) (each-same f g h xs)) (cong (each g xs ,_) (h x))

  -- The member at a place that was found
  Its : Family (Var n) m → Var n → Maybe (Var m) → Set
  Its ps a nothing  = ⊤
  Its ps a (just i) = at ps i ≡ a

  placed : (ps : Family (Var n) m) (a : Var n) → Its ps a (place-in ps a)
  placed {m = zero}  _        a = tt
  placed {m = suc m} (ps , p) a = by (same a p) refl (place-in ps a) (placed ps a)
    where
    by : (b : Bool) → same a p ≡ b → (o : Maybe (Var m)) → Its ps a o → Its (ps , p) a (choose b (just (inl tt)) (one-further o))
    by true  e _        _ = same-eq a p e
    by false _ nothing  _ = tt
    by false _ (just i) h = h

------------------------------------------------------------------------

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; Above ; module Old)
  open Pairs d Shows listed meet meet-exact number number-right using (Some ; some-at ; union)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Covering d Shows listed meet meet-exact number number-right using (closed-inside)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty)

  private
    add : (k l : Limits) (u v : Nat) → Inside k u → Inside l v → Inside (plus k l) (u + v)
    add k l u v (p , q) (p′ , q′) = +-mono (lowest k) u (lowest l) v p p′ , +-mono u (highest k) v (highest l) q q′

  ----------------------------------------------------------------------
  -- 1. The limits at any sound ledger

  limits-right : (which : Choice m) (ys : Family X m) (t : Ledger m) → Sound ys t → (us : List A) → Listing d (Some ys) us → Inside (limits-at which (each number ys) t) (size us)
  limits-right which ys t s us U = by (meets k)
    where
    k = many-bounds which (each number ys) t
    h : Inside k (size us)
    h = many-enclosed ys which t s (planned t) us U
    by : (b : Bool) → Inside (choose b k (closed-by (verdict (each number ys) t) k)) (size us)
    by true  = h
    by false = closed-inside ys t s us U k h

  module _ {n : Nat} (xs : Family X n) (t : Ledger n) (s : Sound xs t) where

    --------------------------------------------------------------------
    -- 2. The ledger of a region

    module _ {m : Nat} (ps : Family (Var n) m) where
      private
        ys = each (at xs) ps

        its : (i : Var m) → at ys i ≡ at xs (at ps i)
        its = at-each (at xs) ps

        -- What the two ledgers say of a pair and of a triple is said of the same members.
        same-pair : (i j : Var m) → Old.of-pair ys i j ≡ Old.of-pair xs (at ps i) (at ps j)
        same-pair i j = trans (cong (λ x → number (meet x (at ys j))) (its i)) (cong (λ y → number (meet (at xs (at ps i)) y)) (its j))

        same-triple : (a : Var n) (h i j : Var m) → at ps h ≡ a → Old.of-triple ys h i j ≡ Old.of-triple xs a (at ps i) (at ps j)
        same-triple a h i j e = trans (cong (λ x → number (meet (meet x (at ys i)) (at ys j))) (trans (its h) (cong (at xs) e)))
          (trans (cong (λ y → number (meet (meet (at xs a) y) (at ys j))) (its i)) (cong (λ y → number (meet (meet (at xs a) (at xs (at ps i))) y)) (its j)))

        looked : (i j : Var m) → look (part t ps) i j ≡ cut t ps (look t (at ps i) (at ps j))
        looked i j = trans (cong (λ row → at row j) (at-each (λ a → each (λ b → cut t ps (look t a b)) ps) ps i)) (at-each (λ b → cut t ps (look t (at ps i) b)) ps j)

        sure : (i j : Var m) (ts : List (Var n × Nat)) → Old.Sure xs (at ps i) (at ps j) ts → Old.Sure ys i j (inside t ps ts)
        sure i j []             _       = tt
        sure i j ((a , v) ∷ ts) (l , h) = by (place-in ps a) (placed ps a)
          where
          by : (o : Maybe (Var m)) → Its ps a o → Old.Sure ys i j (renamed o v (inside t ps ts))
          by nothing  _ = sure i j ts h
          by (just k) e = subst (v ≤_) (sym (same-triple a k i j e)) l , sure i j ts h

        above : (i j : Var m) (ts : List (Var n × Nat)) → Above xs (at ps i) (at ps j) ts → Above ys i j (inside t ps ts)
        above i j []             _       = tt
        above i j ((a , v) ∷ ts) (l , h) = by (place-in ps a) (placed ps a)
          where
          by : (o : Maybe (Var m)) → Its ps a o → Above ys i j (renamed o v (inside t ps ts))
          by nothing  _ = above i j ts h
          by (just k) e = subst (_≤ v) (sym (same-triple a k i j e)) l , above i j ts h

      part-sound : Sound ys (part t ps)
      part-sound = (λ i j → subst (Old.Fits ys i j) (sym (looked i j)) (fits i j)) , λ i j → subst (λ c → Above ys i j (thirds c)) (sym (looked i j)) (above i j (thirds (cell-of i j)) (snd s (at ps i) (at ps j)))
        where
        cell-of : (i j : Var m) → _
        cell-of i j = look t (at ps i) (at ps j)
        fits : (i j : Var m) → Old.Fits ys i j (cut t ps (cell-of i j))
        fits i j = let l , h , r = fst s (at ps i) (at ps j) in
          subst (low (cell-of i j) ≤_) (sym (same-pair i j)) l , subst (_≤ high (cell-of i j)) (sym (same-pair i j)) h , sure i j (thirds (cell-of i j)) r

    --------------------------------------------------------------------
    -- 3. The regions add up

    private
      members : (g : List (Var n)) → Family X (size g)
      members g = each (at xs) (as-family g)

      -- Shown by a member of this list, or of one of these lists
      By : List (Var n) → A → Set
      By g v = Σ (Var n) λ i → (i ∈ g) × Shows (at xs i) v

      By-any : List (List (Var n)) → A → Set
      By-any []       v = ⊥
      By-any (g ∷ gs) v = Some (members g) v ⊎ By-any gs v

      in-members : (g : List (Var n)) (v : A) → Some (members g) v ⇔ By g v
      in-members []      v = (λ ()) , λ { (_ , () , _) }
      in-members (m ∷ g) v = (λ { (inl p) → let i , j , q = fst (in-members g v) p in i , inr j , q ; (inr q) → m , inl refl , q })
                           , λ { (i , inl e , q) → inr (subst (λ i → Shows (at xs i) v) (sym e) q) ; (i , inr j , q) → inl (snd (in-members g v) (i , j , q)) }

      by-one : (gs : List (List (Var n))) (v : A) → By-any gs v → Σ (List (Var n)) λ g → (g ∈ gs) × By g v
      by-one (g ∷ gs) v (inl p) = g , inl refl , fst (in-members g v) p
      by-one (g ∷ gs) v (inr p) = let h , i , q = by-one gs v p in h , inr i , q

      one-by : (gs : List (List (Var n))) (v : A) (g : List (Var n)) → g ∈ gs → By g v → By-any gs v
      one-by (h ∷ gs) v g (inl e) p = inl (snd (in-members h v) (subst (λ h → By h v) (sym e) p))
      one-by (h ∷ gs) v g (inr i) p = inr (one-by gs v g i p)

      shows-none : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
      shows-none x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
        where
        none : (us : List A) → size us ≡ 0 → v ∈ us → ⊥
        none []       _  ()
        none (_ ∷ _) () _

      not-both : (a b : Var n) → Across t a b → (v : A) → Shows (at xs a) v → Shows (at xs b) v → ⊥
      not-both a b (inl e) v p q = shows-none _ (apart-empty xs t s a b e) v (snd (meet-exact (at xs a) (at xs b) v) (p , q))
      not-both a b (inr e) v p q = shows-none _ (apart-empty xs t s b a e) v (snd (meet-exact (at xs b) (at xs a) v) (q , p))

      all-of-them : (gs : List (List (Var n))) → Σ (List A) (Listing d (By-any gs))
      all-of-them []       = [] , (λ a ()) , λ a → (λ ()) , λ ()
      all-of-them (g ∷ gs) = united d (fst (union (members g))) (fst (all-of-them gs)) (snd (union (members g))) (snd (all-of-them gs))

    all-right : (which : {m : Nat} → Choice m) (gs : List (List (Var n))) → Separate t gs → (us : List A) → Listing d (By-any gs) us → Inside (all-in which (each number xs) t gs) (size us)
    all-right which []       _       us U = subst (0 ≤_) (sym z) tt , subst (_≤ 0) (sym z) tt
      where
      z = empty-size d us λ a m → fst (snd U a) m
    all-right which (g ∷ gs) (c , S) us U = subst (Inside (plus (limits-in which N t g) (all-in which N t gs))) (sym total) (add (limits-in which N t g) (all-in which N t gs) (size (fst G)) (size (fst R)) one rest)
      where
      N = each number xs
      G = union (members g)
      R = all-of-them gs
      rest = all-right which gs S (fst R) (snd R)
      one : Inside (limits-in which N t g) (size (fst G))
      one = subst (λ ns → Inside (limits-at which ns (part t (as-family g))) (size (fst G))) numbers (limits-right which (members g) (part t (as-family g)) (part-sound (as-family g)) (fst G) (snd G))
        where
        numbers : each number (members g) ≡ each (at N) (as-family g)
        numbers = trans (each-each (at xs) number (as-family g)) (each-same (λ i → number (at xs i)) (at N) (λ i → sym (at-each number xs i)) (as-family g))
      nowhere : (v : A) → v ∈ [] ⇔ (Some (members g) v × By-any gs v)
      nowhere v = (λ ()) , λ (p , q) →
        let i , j , u = fst (in-members g v) p
            h , k , i′ , j′ , u′ = by-one gs v q
        in ⊥-elim (not-both i i′ (c h k i i′ j j′) v u u′)
      total : size us ≡ size (fst G) + size (fst R)
      total = trans (sym (+-zero (size us))) (either-and-both d (fst G) (fst R) us [] (snd G) (snd R) U ((λ a ()) , nowhere))

    -- The sums of the limits of all regions hold the number of the union.
    regions-right : (which : {m : Nat} → Choice m) (us : List A) → Listing d (Some xs) us → Inside (all-in which (each number xs) t (regions t)) (size us)
    regions-right which us (o , h) = all-right which (regions t) (separate t) us (o , λ v → (λ m → there v (fst (h v) m)) , λ p → snd (h v) (back v p))
      where
      there : (v : A) → Some xs v → By-any (regions t) v
      there v p = let i , q = fst (some-at xs v) p
                      g , j , k = its-region t i
                  in one-by (regions t) v g j (i , k , q)
      back : (v : A) → By-any (regions t) v → Some xs v
      back v p = let g , _ , i , _ , q = by-one (regions t) v p in snd (some-at xs v) (i , q)
