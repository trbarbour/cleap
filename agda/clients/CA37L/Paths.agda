{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L: CA36D's regions are the connected components of a graph. Two members are linked if the ledger doesn't say that they share nothing. That is a statement about what
-- is known: a pair that nobody has solved is a link, too. The statements hold for every ledger that says the same of a pair in both its cells.
--
-- * A path stays in its region, and any two members of a region are connected by a path. So a region is a component.
-- * No region can be divided: whatever the two sides are, some link goes from one to the other.

module CA37L.Paths where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger)
open import CA34H.Cliques using (apart ; names)
open import CA36D.Regions
open import CA36D.Split using (Separate ; separate ; Beyond ; Across ; its-region)

private variable
  A : Set
  n : Nat

-- The ledger has two cells for each pair. Both say that its members are apart, or neither does.
Both-ways : Ledger n → Set
Both-ways {n} t = (a b : Var n) → apart t a b ≡ apart t b a

-- Nothing says that they share nothing.
record Link {n : Nat} (t : Ledger n) (a b : Var n) : Set where
  constructor linked
  field
    one-way   : apart t a b ≡ false
    other-way : apart t b a ≡ false

data Path {n : Nat} (t : Ledger n) (a : Var n) : Var n → Set where
  here : Path t a a
  _over_ : {b c : Var n} → Path t a b → Link t b c → Path t a c
infixl 5 _over_

private
  differ : {A : Set} → true ≡ false → A
  differ ()

  either-one : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  either-one true  = inl refl
  either-one false = inr refl

  in-first : (ms : List A) {ks : List A} {a : A} → a ∈ (ms ++ ks) → (a ∈ ms) ⊎ (a ∈ ks)
  in-first []       i       = inr i
  in-first (m ∷ ms) (inl e) = inl (inl e)
  in-first (m ∷ ms) (inr i) = by (in-first ms i)
    where
    by : _ → _
    by (inl j) = inl (inr j)
    by (inr j) = inr j

module _ {t : Ledger n} where

  back-link : {a b : Var n} → Link t a b → Link t b a
  back-link (linked p q) = linked q p

  _then_ : {a b c : Var n} → Path t a b → Path t b c → Path t a c
  p then here     = p
  p then (q over l) = (p then q) over l

  back : {a b : Var n} → Path t a b → Path t b a
  back here     = here
  back (p over l) = (here over back-link l) then back p

------------------------------------------------------------------------
-- 1. A path stays in its region. This holds for every ledger.

module _ (t : Ledger n) where

  private
    -- Two regions of the list are the same one, or nothing links them.
    one-or-beyond : (gs : List (List (Var n))) → Separate t gs → (g h : List (Var n)) → g ∈ gs → h ∈ gs → (g ≡ h) ⊎ (Beyond t g h ⊎ Beyond t h g)
    one-or-beyond (k ∷ gs) (s , S) g h (inl e) (inl f) = inl (trans (sym e) f)
    one-or-beyond (k ∷ gs) (s , S) g h (inl e) (inr j) = inr (inl (subst (λ k → Beyond t k h) e (s h j)))
    one-or-beyond (k ∷ gs) (s , S) g h (inr i) (inl f) = inr (inr (subst (λ k → Beyond t k g) f (s g i)))
    one-or-beyond (k ∷ gs) (s , S) g h (inr i) (inr j) = one-or-beyond gs S g h i j

    not-across : {a b : Var n} → Link t a b → Across t a b → ⊥
    not-across (linked p q) (inl e) = differ (trans (sym e) p)
    not-across (linked p q) (inr e) = differ (trans (sym e) q)

  link-stays : {a b : Var n} (g : List (Var n)) → g ∈ regions t → a ∈ g → Link t a b → b ∈ g
  link-stays {a} {b} g i j l = let h , k , m = its-region t b in by h m (one-or-beyond (regions t) (separate t) g h i k)
    where
    by : (h : List (Var n)) → b ∈ h → (g ≡ h) ⊎ (Beyond t g h ⊎ Beyond t h g) → b ∈ g
    by h m (inl e)       = subst (b ∈_) (sym e) m
    by h m (inr (inl f)) = ⊥-elim (not-across l (f a b j m))
    by h m (inr (inr f)) = ⊥-elim (not-across (back-link l) (f b a m j))

  path-stays : {a b : Var n} (g : List (Var n)) → g ∈ regions t → a ∈ g → Path t a b → b ∈ g
  path-stays g i j here     = j
  path-stays g i j (p over l) = link-stays g i (path-stays g i j p) l

------------------------------------------------------------------------
-- 2. Any two members of a region are connected.

module _ (t : Ledger n) (W : Both-ways t) where

  private
    link : {a b : Var n} → apart t a b ≡ false → Link t a b
    link {a} {b} e = linked e (trans (sym (W a b)) e)

    -- If this member isn't apart from all of them, there is one to which it is linked.
    linked-to : (i : Var n) (g : List (Var n)) → from-all t i g ≡ false → Σ (Var n) λ m → (m ∈ g) × Link t i m
    linked-to i []      ()
    linked-to i (m ∷ g) e = by (either-one (apart t m i))
      where
      by : (apart t m i ≡ true) ⊎ (apart t m i ≡ false) → Σ (Var n) λ k → (k ∈ (m ∷ g)) × Link t i k
      by (inl d) = let k , j , l = linked-to i g (trans (sym (cong (λ b → choose b (from-all t i g) false) d)) e) in k , inr j , l
      by (inr d) = m , inl refl , back-link (link d)

    Connected : List (Var n) → Set
    Connected g = (a b : Var n) → a ∈ g → b ∈ g → Path t a b

    All-connected : List (List (Var n)) → Set
    All-connected gs = (g : List (Var n)) → g ∈ gs → Connected g

    -- All of its own region are connected with i, and the others were there before.
    From : Var n → List (List (Var n)) → Grown n → Set
    From i gs (grown h hs) = ((a : Var n) → a ∈ h → Path t i a) × ((k : List (Var n)) → k ∈ hs → k ∈ gs)

    grow-from : (i : Var n) (gs : List (List (Var n))) → All-connected gs → From i gs (grow t i gs)
    grow-from i []       _ = (λ { a (inl e) → subst (Path t i) e here ; a (inr ()) }) , λ { k () }
    grow-from i (g ∷ gs) C = by (from-all t i g) refl (grow t i gs) (grow-from i gs λ h j → C h (inr j))
      where
      by : (b : Bool) → from-all t i g ≡ b → (r : Grown n) → From i gs r → From i (g ∷ gs) (beside g b r)
      by true  _ (grown h hs) (own , old) = own , λ { k (inl e) → inl e ; k (inr j) → inr (old k j) }
      by false e (grown h hs) (own , old) = (λ a j → on a (in-first h j)) , λ k j → inr (old k j)
        where
        on : (a : Var n) → (a ∈ h) ⊎ (a ∈ g) → Path t i a
        on a (inl j) = own a j
        on a (inr j) = let m , k , l = linked-to i g e in (here over l) then C g (inl refl) m a k j

    all-connected : (ms : List (Var n)) → All-connected (regions-of t ms)
    all-connected []       g ()
    all-connected (i ∷ ms) = by (grow t i (regions-of t ms)) (grow-from i (regions-of t ms) (all-connected ms))
      where
      by : (r : Grown n) → From i (regions-of t ms) r → All-connected (with-own r)
      by (grown h hs) (own , old) g (inl e) = subst Connected e λ a b j k → back (own a j) then own b k
      by (grown h hs) (own , old) g (inr j) = all-connected ms g (old g j)

  connected : (g : List (Var n)) → g ∈ regions t → (a b : Var n) → a ∈ g → b ∈ g → Path t a b
  connected = all-connected (names (everyone n))

  -- In one region exactly if there is a path
  Together : Var n → Var n → Set
  Together a b = Σ (List (Var n)) λ g → (g ∈ regions t) × ((a ∈ g) × (b ∈ g))

  path-together : {a b : Var n} → Path t a b → Together a b
  path-together {a} p = let g , i , j = its-region t a in g , i , j , path-stays t g i j p

  together-path : {a b : Var n} → Together a b → Path t a b
  together-path {a} {b} (g , i , j , k) = connected g i a b j k

  ----------------------------------------------------------------------
  -- 3. No region can be divided.

  private
    crossing : (side : Var n → Bool) {a b : Var n} → Path t a b → side a ≡ true → side b ≡ false → Σ (Var n) λ c → Σ (Var n) λ d → Path t a c × (Link t c d × ((side c ≡ true) × (side d ≡ false)))
    crossing side here                 e f = differ (trans (sym e) f)
    crossing side (_over_ {b = b} {d} p l) e f = by (either-one (side b))
      where
      by : (side b ≡ true) ⊎ (side b ≡ false) → _
      by (inl h) = b , d , p , l , h , f
      by (inr h) = crossing side p e h

  -- Whatever the two sides are: if the region has a member on each, two of its members on different sides are linked.
  undivided : (side : Var n → Bool) (g : List (Var n)) → g ∈ regions t → (a b : Var n) → a ∈ g → b ∈ g → side a ≡ true → side b ≡ false →
              Σ (Var n) λ c → Σ (Var n) λ d → (c ∈ g) × ((d ∈ g) × (Link t c d × ((side c ≡ true) × (side d ≡ false))))
  undivided side g i a b j k e f = let c , d , p , l , h = crossing side (connected g i a b j k) e f
                                       m = path-stays t g i j p
                                   in c , d , m , link-stays t g i m l , l , h

  -- So wherever members are divided so that nothing links the sides, each region is on one side.
  on-one-side : (side : Var n → Bool) → ((a b : Var n) → side a ≡ true → side b ≡ false → Link t a b → ⊥) → (g : List (Var n)) → g ∈ regions t → (a b : Var n) → a ∈ g → b ∈ g → side a ≡ true → side b ≡ true
  on-one-side side none g i a b j k e = by (either-one (side b))
    where
    by : (side b ≡ true) ⊎ (side b ≡ false) → side b ≡ true
    by (inl f) = f
    by (inr f) = let c , d , _ , _ , l , h , h′ = undivided side g i a b j k e f in ⊥-elim (none c d h h′ l)
