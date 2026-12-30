{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R: CA33E's interval for four closed sets. Either it is one number, or it goes from 0 to the smallest
-- triple, which isn't empty (`known-or-open`). In the second case the four sets pass each of the twelve tests
-- that could rule out 0. So these tests never narrow the interval.
module CA34R.Ends where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; _≤ᵇ_ ; choose ; Means ; tested ; test-true ; +-comm ; more ; smaller ; smaller-fits)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (size)
open import CA23S.Lists using (both-ways)
open import CA28P.Lists using (Listing)
open import CA30R.Ledger using (Limits ; from-to ; lowest ; highest ; larger)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA33E.Interval
open import CA33E.Right using (module Interval)
open import CA34E.Closed using (Closed)
open import CA34E.Four using (Laws ; module Four)
open import CA34R.Room using (module Rooms)
open import CA34R.Zero

------------------------------------------------------------------------
-- 1. Numbers

private
  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → a ≤ choose d b a
    by true  l = l
    by false _ = ≤-refl a

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false l = ≤-trans b (suc b) a (more 1 b) l

  left-of : Side → Nat
  left-of (s , p) = s - p

  at-most-largest : (ss : List Side) (x : Side) → x ∈ ss → left-of x ≤ largest-of ss
  at-most-largest ((s , p) ∷ ss) x (inl e) = subst (λ y → left-of y ≤ larger (s - p) (largest-of ss)) e (larger-first (s - p) (largest-of ss))
  at-most-largest ((s , p) ∷ ss) x (inr m) = ≤-trans (left-of x) (largest-of ss) (larger (s - p) (largest-of ss)) (at-most-largest ss x m) (larger-second (s - p) (largest-of ss))

  Below-pairs : List Side → Set
  Below-pairs []             = ⊤
  Below-pairs ((s , p) ∷ ss) = (s ≤ p) × Below-pairs ss

  none-over : (ss : List Side) → Below-pairs ss → largest-of ss ≡ 0
  none-over []             _       = refl
  none-over ((s , p) ∷ ss) (l , h) = trans (cong (λ k → larger k (largest-of ss)) (nothing-left s p l)) (none-over ss h)
    where
    nothing-left : (s p : Nat) → s ≤ p → (s - p) ≡ 0
    nothing-left zero    zero    _ = refl
    nothing-left zero    (suc p) _ = refl
    nothing-left (suc s) (suc p) l = nothing-left s p l

  taken : (p t : Nat) → ((p + t) - p) ≡ t
  taken zero    t = refl
  taken (suc p) t = taken p t

  over-or-not : (s p : Nat) → (s ≤ p) ⊎ (suc p ≤ s)
  over-or-not zero    p       = inl tt
  over-or-not (suc s) zero    = inr tt
  over-or-not (suc s) (suc p) = over-or-not s p

  limits-are : (k : Limits) {l h : Nat} → lowest k ≡ l → highest k ≡ h → k ≡ from-to l h
  limits-are (from-to _ _) refl refl = refl

All : {A : Set} → (A → Set) → List A → Set
All P []       = ⊤
All P (x ∷ xs) = P x × All P xs

-- The first number is at most the second one.
Fit : Nat × Nat → Set
Fit (k , l) = k ≤ l

private
  both-lists : (xs ys : List (Nat × Nat)) → All Fit xs → All Fit ys → All Fit (xs ++ ys)
  both-lists []       ys _       k = k
  both-lists (x ∷ xs) ys (p , h) k = p , both-lists xs ys h k

fits : (ps : List (Nat × Nat)) → All Fit ps → all-fit ps ≡ true
fits []             _       = refl
fits ((k , l) ∷ ps) (h , hs) = trans (cong (λ b → choose b (all-fit ps) false) (test-true k l h)) (fits ps hs)

-- And back
read : (ps : List (Nat × Nat)) → all-fit ps ≡ true → All Fit ps
read []             _ = tt
read ((k , l) ∷ ps) h = by (k ≤ᵇ l) (tested k l) h
  where
  by : (d : Bool) → Means k l d → choose d (all-fit ps) false ≡ true → (k ≤ l) × All Fit ps
  by true  p h = p , read ps h
  by false _ ()

-- The tests of the four members together
joined : (n : Proper) → let open Proper n in
         All Fit (room-tests w (wx , wy , wz) (wxy , wxz , wyz)) → All Fit (room-tests x (wx , xy , xz) (wxy , wxz , xyz)) →
         All Fit (room-tests y (wy , xy , yz) (wxy , wyz , xyz)) → All Fit (room-tests z (wz , xz , yz) (wxz , wyz , xyz)) → zero-open? n ≡ true
joined n h₁ h₂ h₃ h₄ = by (no-empty n) (fits (zero-tests n) (both-lists W (X ++ (Y ++ Z)) h₁ (both-lists X (Y ++ Z) h₂ (both-lists Y Z h₃ h₄))))
  where
  open Proper n
  W = room-tests w (wx , wy , wz) (wxy , wxz , wyz)
  X = room-tests x (wx , xy , xz) (wxy , wxz , xyz)
  Y = room-tests y (wy , xy , yz) (wxy , wyz , xyz)
  Z = room-tests z (wz , xz , yz) (wxz , wyz , xyz)
  by : (d : Bool) {b : Bool} → b ≡ true → choose d b true ≡ true
  by true  h = h
  by false _ = refl

------------------------------------------------------------------------
-- 2. Four closed sets

module Ends {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
            (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
            (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x)
            (f : A → A → A → A) (laws : Laws f) (closed : (x : X) → Closed f (Shows x)) where

  open Numbers d Shows listed meet meet-exact number number-right using (same-number)
  open Interval d Shows listed meet meet-exact number number-right using (numbers ; four-between)
  open Four d Shows listed meet meet-exact number number-right f laws closed using (smallest-triple ; upper-limit ; singleton)
  open Rooms d Shows listed meet meet-exact number number-right f laws closed using (whole-pair ; Room ; room)

  private
    out : (x y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows x v × (Shows y v × Shows z v)
    out x y z v s = let l , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) l in p , q , r

    into : (x y z : X) (v : A) → Shows x v → Shows y v → Shows z v → Shows (meet (meet x y) z) v
    into x y z v p q r = snd (meet-exact (meet x y) z v) (snd (meet-exact x y v) (p , q) , r)

    swap : (x y : X) → number (meet x y) ≡ number (meet y x)
    swap x y = same-number _ _ λ v → turned x y v , turned y x v
      where
      turned : (x y : X) (v : A) → Shows (meet x y) v → Shows (meet y x) v
      turned x y v s = let p , r = fst (meet-exact x y v) s in snd (meet-exact y x v) (r , p)

    -- The first two, or the last two, change places.
    swap-first : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet y x) z)
    swap-first x y z = same-number _ _ λ v → (λ s → let p , q , r = out x y z v s in into y x z v q p r) , λ s → let p , q , r = out y x z v s in into x y z v q p r

    swap-last : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet x z) y)
    swap-last x y z = same-number _ _ λ v → (λ s → let p , q , r = out x y z v s in into x z y v p r q) , λ s → let p , q , r = out x z y v s in into x y z v p r q

    to-front : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet z x) y)
    to-front x y z = trans (swap-last x y z) (swap-first x z y)

    to-end : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet y z) x)
    to-end x y z = trans (swap-first x y z) (swap-last y x z)

  ----------------------------------------------------------------------
  -- The three tests of one member, whose numbers may come in another order

  private
    member : (a b c e : X) {ab ac ae abc abe ace : Nat} →
             number (meet a b) ≡ ab → number (meet a c) ≡ ac → number (meet a e) ≡ ae →
             number (meet (meet a b) c) ≡ abc → number (meet (meet a b) e) ≡ abe → number (meet (meet a c) e) ≡ ace →
             Room a b c e → Room a b e c → Room a c e b → All Fit (room-tests (number a) (ab , ac , ae) (abc , abe , ace))
    member a b c e refl refl refl refl refl refl r₁ r₂ r₃ =
        r₁
      , subst Fit (pair (cong (_+ U) (turn-last B C E)) (cong (number a +_) (trans (sums-to (sym (swap-last a c e))) (swap-three T U V)))) r₂
      , subst Fit (pair (cong (_+ V) (turn-first C E B)) (cong (number a +_) (trans (sums-two (sym (swap-last a b c)) (sym (swap-last a b e))) (turn-back V T U)))) r₃
      , tt
      where
      B = number (meet a b)
      C = number (meet a c)
      E = number (meet a e)
      T = number (meet (meet a b) c)
      U = number (meet (meet a b) e)
      V = number (meet (meet a c) e)
      pair : {k k′ l l′ : Nat} → k ≡ k′ → l ≡ l′ → _≡_ {A = Nat × Nat} (k , l) (k′ , l′)
      pair refl refl = refl
      sums-to : {v : Nat} → v ≡ V → U + (T + v) ≡ U + (T + V)
      sums-to refl = refl
      sums-two : {t u : Nat} → t ≡ T → u ≡ U → V + (t + u) ≡ V + (T + U)
      sums-two refl refl = refl
      turn-last : (k l m : Nat) → k + (m + l) ≡ k + (l + m)
      turn-last k l m = cong (k +_) (+-comm m l)
      swap-three : (t u v : Nat) → u + (t + v) ≡ t + (u + v)
      swap-three t u v = arrange (t ∷ u ∷ v ∷ []) (# 1 ⊕ (# 0 ⊕ # 2)) (# 0 ⊕ (# 1 ⊕ # 2)) refl
      turn-first : (k l m : Nat) → k + (l + m) ≡ m + (k + l)
      turn-first k l m = arrange (k ∷ l ∷ m ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 2 ⊕ (# 0 ⊕ # 1)) refl
      turn-back : (v t u : Nat) → v + (t + u) ≡ t + (u + v)
      turn-back v t u = arrange (v ∷ t ∷ u ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 2 ⊕ # 0)) refl

    -- If each two of its triples fit into their pair,
    fitting : (a b c e : X) {ab ac ae abc abe ace : Nat} →
              number (meet a b) ≡ ab → number (meet a c) ≡ ac → number (meet a e) ≡ ae →
              number (meet (meet a b) c) ≡ abc → number (meet (meet a b) e) ≡ abe → number (meet (meet a c) e) ≡ ace →
              1 ≤ abc → 1 ≤ abe → 1 ≤ ace → abc + abe ≤ ab → abc + ace ≤ ac → abe + ace ≤ ae →
              All Fit (room-tests (number a) (ab , ac , ae) (abc , abe , ace))
    fitting a b c e refl refl refl refl refl refl u v w p q r = member a b c e refl refl refl refl refl refl
      (room a b c e v w r)
      (room a b e c u (subst (1 ≤_) last w) (subst (λ k → number (meet (meet a b) c) + k ≤ number (meet a c)) last q))
      (room a c e b (subst (1 ≤_) (swap-last a b c) u) (subst (1 ≤_) (swap-last a b e) v) (both (swap-last a b c) (swap-last a b e) p))
      where
      last = swap-last a c e
      both : {k k′ l l′ m : Nat} → k ≡ k′ → l ≡ l′ → k + l ≤ m → k′ + l′ ≤ m
      both refl refl h = h

    -- or if nothing is in all four
    apart : (a b c e : X) {ab ac ae abc abe ace : Nat} →
            number (meet a b) ≡ ab → number (meet a c) ≡ ac → number (meet a e) ≡ ae →
            number (meet (meet a b) c) ≡ abc → number (meet (meet a b) e) ≡ abe → number (meet (meet a c) e) ≡ ace →
            1 ≤ abc → 1 ≤ abe → 1 ≤ ace → ((x : A) → (Shows a x × Shows b x) × (Shows c x × Shows e x) → ⊥) →
            All Fit (room-tests (number a) (ab , ac , ae) (abc , abe , ace))
    apart a b c e refl refl refl refl refl refl u v w none = member a b c e refl refl refl refl refl refl
      (singleton a b c e (nothing-in b c e λ x p q r s → none x ((p , q) , r , s)) v w)
      (singleton a b e c (nothing-in b e c λ x p q s r → none x ((p , q) , r , s)) u (subst (1 ≤_) (swap-last a c e) w))
      (singleton a c e b (nothing-in c e b λ x p r s q → none x ((p , q) , r , s)) (subst (1 ≤_) (swap-last a b c) u) (subst (1 ≤_) (swap-last a b e) v))
      where
      nothing-in : (x y z : X) → ((v : A) → Shows a v → Shows x v → Shows y v → Shows z v → ⊥) → number (meet (meet (meet a x) y) z) ≡ 0
      nothing-in x y z h = trans (sym (number-right t (fst (listed t)) (snd (listed t)))) (by (fst (listed t)) λ v m → fst (snd (snd (listed t)) v) m)
        where
        t = meet (meet (meet a x) y) z
        by : (xs : List A) → ((v : A) → v ∈ xs → Shows t v) → size xs ≡ 0
        by []      _ = refl
        by (v ∷ _) k = let l , s = fst (meet-exact _ _ v) (k v (inl refl)) ; p , q , r = out a x y v l in ⊥-elim (h v p q r s)

  ----------------------------------------------------------------------
  -- The interval

  module _ (a b c e : X) where
    private
      n = numbers a b c e
      open Proper n
      k = four-limits n
      m = smallest-triple n
      q = number (meet (meet (meet a b) c) e)

      m₁ : (m ≤ wxy) × (m ≤ smaller wxz (smaller wyz xyz))
      m₁ = smaller-fits wxy _ m (≤-refl m)
      m₂ : (m ≤ wxz) × (m ≤ smaller wyz xyz)
      m₂ = smaller-fits wxz _ m (snd m₁)
      m₃ : (m ≤ wyz) × (m ≤ xyz)
      m₃ = smaller-fits wyz xyz m (snd m₂)

    -- One number, and all four share this many
    Known : Set
    Known = k ≡ from-to q q

    -- From 0 to the smallest triple, which isn't empty
    Open : Set
    Open = (k ≡ from-to 0 m) × ((1 ≤ m) × (zero-open? n ≡ true))

    private
      known : q ≤ lowest k → m ≤ q → Known
      known l h = limits-are k (both-ways (lowest k) q (fst (four-between a b c e)) l)
                               (both-ways (highest k) q (subst (_≤ q) (sym (upper-limit a b c e)) h) (snd (four-between a b c e)))

      -- A pair and its two triples: they fit, or one triple is the pair and all is known.
      look-at : (x y z o : X) {p s t : Nat} → number (meet x y) ≡ p → number (meet (meet x y) z) ≡ s → number (meet (meet x y) o) ≡ t →
                ((v : A) → Shows (meet (meet (meet x y) z) o) v ⇔ Shows (meet (meet (meet a b) c) e) v) →
                (s + t , p) ∈ at-least n → m ≤ s → m ≤ t → (s + t ≤ p) ⊎ Known
      look-at x y z o {p} {s} {t} refl refl refl four i g h = by (over-or-not (s + t) p)
        where
        same : number (meet (meet (meet x y) z) o) ≡ q
        same = same-number _ _ four
        -- The rest r beside the whole pair is what all four share.
        rest : (r : Nat) → s + t ≡ p + r → q ≡ r → m ≤ r → Known
        rest r sum is l = known (subst (_≤ lowest k) (trans (cong (_- p) sum) (trans (taken p r) (sym is))) (at-most-largest (at-least n) (s + t , p) i)) (subst (m ≤_) (sym is) l)
        by : (s + t ≤ p) ⊎ (suc p ≤ s + t) → (s + t ≤ p) ⊎ Known
        by (inl l) = inl l
        by (inr o₁) = inr (at (whole-pair (meet x y) z o o₁))
          where
          at : _ → Known
          at (inl (whole , is)) = rest t (cong (_+ t) whole) (trans (sym same) is) h
          at (inr (whole , is)) = rest s (trans (cong (s +_) whole) (+-comm s p)) (trans (sym same) is) g

      -- What all four share, with the members in another order
      four : (x y z o : X) (v : A) → Shows (meet (meet (meet x y) z) o) v ⇔ ((Shows x v × Shows y v) × (Shows z v × Shows o v))
      four x y z o v = (λ s → let l , w = fst (meet-exact _ _ v) s ; p , q , r = out x y z v l in (p , q) , r , w) , λ ((p , q) , r , w) → snd (meet-exact _ _ v) (into x y z v p q r , w)

      order : (x y z o : X) → ((v : A) → ((Shows x v × Shows y v) × (Shows z v × Shows o v)) ⇔ ((Shows a v × Shows b v) × (Shows c v × Shows e v))) →
              (v : A) → Shows (meet (meet (meet x y) z) o) v ⇔ Shows (meet (meet (meet a b) c) e) v
      order x y z o h v = (λ s → snd (four a b c e v) (fst (h v) (fst (four x y z o v) s))) , λ s → snd (four x y z o v) (snd (h v) (fst (four a b c e v) s))

    known-or-open : Known ⊎ Open
    known-or-open = with-1 (look-at a b c e refl refl refl (order a b c e λ v → (λ s → s) , λ s → s) (inl refl) (fst m₁) (fst m₂))
      where
      with-0 : Below-pairs (at-least n) → (m₀ : Nat) → m ≡ m₀ → Known ⊎ Open
      with-0 h zero    is = inl (known (subst (_≤ lowest k) (sym q-0) tt) (subst (_≤ q) (sym is) tt))
        where
        q-0 : q ≡ 0
        q-0 = both-ways q 0 (subst (q ≤_) (trans (upper-limit a b c e) is) (snd (four-between a b c e))) tt
      with-0 h@(h₁ , h₂ , h₃ , h₄ , h₅ , h₆ , _) (suc m₀) is =
        inr (limits-are k (none-over (at-least n) h) (upper-limit a b c e) , some , joined n
          (fitting a b c e refl refl refl refl refl refl t₁ t₂ t₃ h₁ h₂ h₃)
          (fitting b a c e (swap b a) refl refl (swap-first b a c) (swap-first b a e) refl t₁ t₂ t₄ h₁ h₄ h₅)
          (fitting c a b e (swap c a) (swap c b) refl (sym (to-front a b c)) (swap-first c a e) (swap-first c b e) t₁ t₃ t₄ h₂ h₄ h₆)
          (fitting e a b c (swap e a) (swap e b) (swap e c) (sym (to-front a b e)) (sym (to-front a c e)) (sym (to-front b c e)) t₂ t₃ t₄ h₃ h₅ h₆))
        where
        some : 1 ≤ m
        some = subst (1 ≤_) (sym is) tt
        t₁ : 1 ≤ wxy
        t₁ = ≤-trans 1 m wxy some (fst m₁)
        t₂ : 1 ≤ wxz
        t₂ = ≤-trans 1 m wxz some (fst m₂)
        t₃ : 1 ≤ wyz
        t₃ = ≤-trans 1 m wyz some (fst m₃)
        t₄ : 1 ≤ xyz
        t₄ = ≤-trans 1 m xyz some (snd m₃)
      with-6 : (wxy + wxz ≤ wx) → (wxy + wyz ≤ wy) → (wxz + wyz ≤ wz) → (wxy + xyz ≤ xy) → (wxz + xyz ≤ xz) → (wyz + xyz ≤ yz) ⊎ Known → Known ⊎ Open
      with-6 h₁ h₂ h₃ h₄ h₅ (inl h₆) = with-0 (h₁ , h₂ , h₃ , h₄ , h₅ , h₆ , tt) m refl
      with-6 _ _ _ _ _ (inr h) = inl h
      with-5 : (wxy + wxz ≤ wx) → (wxy + wyz ≤ wy) → (wxz + wyz ≤ wz) → (wxy + xyz ≤ xy) → (wxz + xyz ≤ xz) ⊎ Known → Known ⊎ Open
      with-5 h₁ h₂ h₃ h₄ (inl h₅) = with-6 h₁ h₂ h₃ h₄ h₅ (look-at c e a b refl (sym (to-end a c e)) (sym (to-end b c e))
        (order c e a b λ v → (λ ((r , s) , p , q) → (p , q) , r , s) , λ ((p , q) , r , s) → (r , s) , p , q) (inr (inr (inr (inr (inr (inl refl)))))) (fst m₃) (snd m₃))
      with-5 _ _ _ _ (inr h) = inl h
      with-4 : (wxy + wxz ≤ wx) → (wxy + wyz ≤ wy) → (wxz + wyz ≤ wz) → (wxy + xyz ≤ xy) ⊎ Known → Known ⊎ Open
      with-4 h₁ h₂ h₃ (inl h₄) = with-5 h₁ h₂ h₃ h₄ (look-at b e a c refl (sym (to-end a b e)) (swap-last b e c)
        (order b e a c λ v → (λ ((q , s) , p , r) → (p , q) , r , s) , λ ((p , q) , r , s) → (q , s) , p , r) (inr (inr (inr (inr (inl refl))))) (fst m₂) (snd m₃))
      with-4 _ _ _ (inr h) = inl h
      with-3 : (wxy + wxz ≤ wx) → (wxy + wyz ≤ wy) → (wxz + wyz ≤ wz) ⊎ Known → Known ⊎ Open
      with-3 h₁ h₂ (inl h₃) = with-4 h₁ h₂ h₃ (look-at b c a e refl (sym (to-end a b c)) refl
        (order b c a e λ v → (λ ((q , r) , p , s) → (p , q) , r , s) , λ ((p , q) , r , s) → (q , r) , p , s) (inr (inr (inr (inl refl)))) (fst m₁) (snd m₃))
      with-3 _ _ (inr h) = inl h
      with-2 : (wxy + wxz ≤ wx) → (wxy + wyz ≤ wy) ⊎ Known → Known ⊎ Open
      with-2 h₁ (inl h₂) = with-3 h₁ h₂ (look-at a e b c refl (swap-last a e b) (swap-last a e c)
        (order a e b c λ v → (λ ((p , s) , q , r) → (p , q) , r , s) , λ ((p , q) , r , s) → (p , s) , q , r) (inr (inr (inl refl))) (fst m₂) (fst m₃))
      with-2 _ (inr h) = inl h
      with-1 : (wxy + wxz ≤ wx) ⊎ Known → Known ⊎ Open
      with-1 (inl h₁) = with-2 h₁ (look-at a c b e refl (swap-last a c b) refl
        (order a c b e λ v → (λ ((p , r) , q , s) → (p , q) , r , s) , λ ((p , q) , r , s) → (p , r) , q , s) (inr (inl refl)) (fst m₁) (fst m₃))
      with-1 (inr h) = inl h

    -- If nothing is in all four, the twelve tests are passed. So they never rule out a 0 that is right.
    zero-right : q ≡ 0 → zero-open? n ≡ true
    zero-right none = by (no-empty n) refl
      where
      no-tuple : (v : A) → (Shows a v × Shows b v) × (Shows c v × Shows e v) → ⊥
      no-tuple v s = at (fst (listed t)) (snd (snd (snd (listed t)) v) (snd (four a b c e v) s)) (trans (number-right t (fst (listed t)) (snd (listed t))) none)
        where
        t = meet (meet (meet a b) c) e
        at : (xs : List A) → v ∈ xs → size xs ≡ 0 → ⊥
        at (_ ∷ _) _ ()
      by : (d : Bool) → no-empty n ≡ d → zero-open? n ≡ true
      by false h = cong (λ d → choose d (all-fit (zero-tests n)) true) h
      by true  h = let t₁ , t₂ , t₃ , t₄ , _ = read ((1 , wxy) ∷ (1 , wxz) ∷ (1 , wyz) ∷ (1 , xyz) ∷ []) h in
        joined n
          (apart a b c e refl refl refl refl refl refl t₁ t₂ t₃ no-tuple)
          (apart b a c e (swap b a) refl refl (swap-first b a c) (swap-first b a e) refl t₁ t₂ t₄ λ v ((q , p) , r , s) → no-tuple v ((p , q) , r , s))
          (apart c a b e (swap c a) (swap c b) refl (sym (to-front a b c)) (swap-first c a e) (swap-first c b e) t₁ t₃ t₄ λ v ((r , p) , q , s) → no-tuple v ((p , q) , r , s))
          (apart e a b c (swap e a) (swap e b) (swap e c) (sym (to-front a b e)) (sym (to-front a c e)) (sym (to-front b c e)) t₂ t₃ t₄ λ v ((s , p) , q , r) → no-tuple v ((p , q) , r , s))
