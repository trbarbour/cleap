{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, the theorems about the regions, for every ledger.
--
-- * Each member is in the regions exactly once.
-- * Two members in different regions are apart by the ledger. So a pair that isn't solved is never between two regions.

module CA36D.Split where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose ; +-assoc ; +-comm)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone ; same)
open import CA30R.Ledger using (Ledger)
open import CA34H.Cliques using (apart ; names)
open import CA36D.Regions

private variable
  A B : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. How often a member is in a list, and in a list of regions

one-if : Bool → Nat
one-if true  = 1
one-if false = 0

times : Var n → List (Var n) → Nat
times a []       = 0
times a (m ∷ ms) = one-if (same a m) + times a ms

in-all : Var n → List (List (Var n)) → Nat
in-all a []       = 0
in-all a (g ∷ gs) = times a g + in-all a gs

private
  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  times-both : (a : Var n) (ms ks : List (Var n)) → times a (ms ++ ks) ≡ times a ms + times a ks
  times-both a []       ks = refl
  times-both a (m ∷ ms) ks = trans (cong (one-if (same a m) +_) (times-both a ms ks)) (sym (+-assoc (one-if (same a m)) (times a ms) (times a ks)))

  same-eq : (a b : Var n) → same a b ≡ true → b ≡ a
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

  mapped : (B → A) → List B → List A
  mapped f []       = []
  mapped f (b ∷ bs) = f b ∷ mapped f bs

  names-each : (f : B → A) (ys : Family B m) → names (each f ys) ≡ mapped f (names ys)
  names-each {m = zero}  f _        = refl
  names-each {m = suc m} f (ys , y) = cong (f y ∷_) (names-each f ys)

  not-newest : (ms : List (Var n)) → times {suc n} (inl tt) (mapped inr ms) ≡ 0
  not-newest []       = refl
  not-newest (m ∷ ms) = not-newest ms

  older : (a : Var n) (ms : List (Var n)) → times {suc n} (inr a) (mapped inr ms) ≡ times a ms
  older a []       = refl
  older a (m ∷ ms) = cong (one-if (same a m) +_) (older a ms)

once-each : (n : Nat) (a : Var n) → times a (names (everyone n)) ≡ 1
once-each (suc n) (inl _) = cong suc (trans (cong (times (inl tt)) (names-each inr (everyone n))) (not-newest (names (everyone n))))
once-each (suc n) (inr a) = trans (cong (times (inr a)) (names-each inr (everyone n))) (trans (older a (names (everyone n))) (once-each n a))

private
  beside-counts : (a : Var n) (o k : Nat) (g : List (Var n)) (b : Bool) (r : Grown n) → in-all a (with-own r) ≡ o + k → in-all a (with-own (beside g b r)) ≡ o + (times a g + k)
  beside-counts a o k g true  (grown h hs) e = trans (swapped (times a h) (times a g) (in-all a hs)) (trans (cong (times a g +_) e) (swapped (times a g) o k))
  beside-counts a o k g false (grown h hs) e = trans (cong (_+ in-all a hs) (trans (times-both a h g) (+-comm (times a h) (times a g))))
    (trans (+-assoc (times a g) (times a h) (in-all a hs)) (trans (cong (times a g +_) e) (swapped (times a g) o k)))

  -- What is counted is there.
  is-in : (a : Var n) {k : Nat} (ms : List (Var n)) → times a ms ≡ suc k → a ∈ ms
  is-in a []       ()
  is-in a (m ∷ ms) = by (same a m) refl
    where
    by : (b : Bool) → same a m ≡ b → one-if b + times a ms ≡ suc _ → a ∈ (m ∷ ms)
    by true  e _ = inl (same-eq a m e)
    by false _ e = inr (is-in a ms e)

  in-one : (a : Var n) {k : Nat} (gs : List (List (Var n))) → in-all a gs ≡ suc k → Σ (List (Var n)) λ g → (g ∈ gs) × (a ∈ g)
  in-one a []       ()
  in-one a (g ∷ gs) = by (times a g) refl
    where
    by : (c : Nat) → times a g ≡ c → c + in-all a gs ≡ suc _ → Σ (List (Var _)) λ h → (h ∈ (g ∷ gs)) × (a ∈ h)
    by (suc c) e _ = g , inl refl , is-in a g e
    by zero    _ e = let h , i , j = in-one a gs e in h , inr i , j

  either : (ms : List A) {ks : List A} {a : A} → a ∈ (ms ++ ks) → (a ∈ ms) ⊎ (a ∈ ks)
  either []       i       = inr i
  either (m ∷ ms) (inl e) = inl (inl e)
  either (m ∷ ms) (inr i) = by (either ms i)
    where
    by : _ → _
    by (inl j) = inl (inr j)
    by (inr j) = inr j

  both-yes : (a b : Bool) → choose a b false ≡ true → (a ≡ true) × (b ≡ true)
  both-yes true  b e = refl , e
  both-yes false b ()

module _ (t : Ledger n) where

  ----------------------------------------------------------------------
  -- 2. Each member once

  regions-count : (a : Var n) (ms : List (Var n)) → in-all a (regions-of t ms) ≡ times a ms
  regions-count a []       = refl
  regions-count a (i ∷ ms) = trans (grown-by i (regions-of t ms)) (cong (one-if (same a i) +_) (regions-count a ms))
    where
    grown-by : (i : Var n) (gs : List (List (Var n))) → in-all a (with-own (grow t i gs)) ≡ one-if (same a i) + in-all a gs
    grown-by i []       = +-assoc (one-if (same a i)) 0 0
    grown-by i (g ∷ gs) = beside-counts a (one-if (same a i)) (in-all a gs) g (from-all t i g) (grow t i gs) (grown-by i gs)

  exactly-once : (a : Var n) → in-all a (regions t) ≡ 1
  exactly-once a = trans (regions-count a (names (everyone n))) (once-each n a)

  its-region : (a : Var n) → Σ (List (Var n)) λ g → (g ∈ regions t) × (a ∈ g)
  its-region a = in-one a (regions t) (exactly-once a)

  ----------------------------------------------------------------------
  -- 3. Nothing open between two regions

  -- The ledger says it in one of its two cells.
  Across : Var n → Var n → Set
  Across a b = (apart t a b ≡ true) ⊎ (apart t b a ≡ true)

  Beyond : List (Var n) → List (Var n) → Set
  Beyond g h = (a b : Var n) → a ∈ g → b ∈ h → Across a b

  Separate : List (List (Var n)) → Set
  Separate []       = ⊤
  Separate (g ∷ gs) = ((h : List (Var n)) → h ∈ gs → Beyond g h) × Separate gs

  private
    turned : {a b : Var n} → Across a b → Across b a
    turned (inl e) = inr e
    turned (inr e) = inl e

    from-each : (i : Var n) (g : List (Var n)) → from-all t i g ≡ true → (a : Var n) → a ∈ g → apart t a i ≡ true
    from-each i []       e a ()
    from-each i (m ∷ ms) e a (inl p) = subst (λ m → apart t m i ≡ true) p (fst (both-yes (apart t m i) (from-all t i ms) e))
    from-each i (m ∷ ms) e a (inr j) = from-each i ms (snd (both-yes (apart t m i) (from-all t i ms) e)) a j

    -- The region of i has only i and members of the regions before, and the others were there before.
    From : Var n → List (List (Var n)) → Grown n → Set
    From i gs (grown h hs) = ((a : Var n) → a ∈ h → (a ≡ i) ⊎ Σ (List (Var n)) λ g → (g ∈ gs) × (a ∈ g)) × ((k : List (Var n)) → k ∈ hs → k ∈ gs)

    beside-from : (i : Var n) (g : List (Var n)) (gs : List (List (Var n))) (b : Bool) (r : Grown n) → From i gs r → From i (g ∷ gs) (beside g b r)
    beside-from i g gs b (grown h hs) (own , old) = by b
      where
      further : (a : Var n) → a ∈ h → (a ≡ i) ⊎ Σ (List (Var n)) λ k → (k ∈ (g ∷ gs)) × (a ∈ k)
      further a j = on (own a j)
        where
        on : _ → _
        on (inl e)           = inl e
        on (inr (k , l , m)) = inr (k , inr l , m)
      by : (b : Bool) → From i (g ∷ gs) (beside g b (grown h hs))
      by true  = further , λ { k (inl e) → inl e ; k (inr l) → inr (old k l) }
      by false = (λ a j → on a (either h j)) , λ k l → inr (old k l)
        where
        on : (a : Var n) → (a ∈ h) ⊎ (a ∈ g) → _
        on a (inl j) = further a j
        on a (inr j) = inr (g , inl refl , j)

    grow-from : (i : Var n) (gs : List (List (Var n))) → From i gs (grow t i gs)
    grow-from i []       = (λ { a (inl e) → inl (sym e) ; a (inr ()) }) , λ { k () }
    grow-from i (g ∷ gs) = beside-from i g gs (from-all t i g) (grow t i gs) (grow-from i gs)

    grow-separate : (i : Var n) (gs : List (List (Var n))) → Separate gs → Separate (with-own (grow t i gs))
    grow-separate i []       _       = (λ { h () }) , tt
    grow-separate i (g ∷ gs) (s , S) = by (from-all t i g) refl (grow t i gs) (grow-from i gs) (grow-separate i gs S)
      where
      by : (b : Bool) → from-all t i g ≡ b → (r : Grown n) → From i gs r → Separate (with-own r) → Separate (with-own (beside g b r))
      by true  e (grown h hs) (own , old) (u , U) = (λ { k (inl p) → subst (Beyond h) p to-g ; k (inr j) → u k j }) , (λ k j → s k (old k j)) , U
        where
        to-g : Beyond h g
        to-g a b j l = on (own a j)
          where
          on : _ → Across a b
          on (inl p)           = inr (subst (λ a → apart t b a ≡ true) (sym p) (from-each i g e b l))
          on (inr (k , m , o)) = turned (s k m b a l o)
      by false _ (grown h hs) (own , old) (u , U) = (λ k j a b l m → on k j a b m (either h l)) , U
        where
        on : (k : List (Var n)) → k ∈ hs → (a b : Var n) → b ∈ k → (a ∈ h) ⊎ (a ∈ g) → Across a b
        on k j a b m (inl l) = u k j a b l m
        on k j a b m (inr l) = s k (old k j) a b l m

    all-separate : (ms : List (Var n)) → Separate (regions-of t ms)
    all-separate []       = tt
    all-separate (i ∷ ms) = grow-separate i (regions-of t ms) (all-separate ms)

  separate : Separate (regions t)
  separate = all-separate (names (everyone n))
