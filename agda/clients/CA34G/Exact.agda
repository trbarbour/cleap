{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34G, the theorems, for all blocks, finite lists of terms and numbers of members.
--
-- * The table has the masses of joint blocks, whatever the order of the members that are asked for (1).
-- * Along any plan a term's limits are CA32G's for the members in that order (2).
-- * `ENCLOSES`: the added limits enclose the mass of the union, for the shared forest, for a forest for each term, and with
--   the better limit of each term in each direction (3).
-- * `never-above`: with CA30E's test, the upper limit of the separate forests isn't above that of any single forest.
--   `shared-best`: the shared forest is the best single one (4).
module CA34G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (smaller ; smaller-fits ; choose ; _≤ᵇ_ ; Means ; tested)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA13H.Store using (Store ; solve)
open import CA18H.Lists using (total)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; ≤-same)
open import CA24K.Classes using (as-row)
open import CA27F.Exact using (Shows ; Lists ; joint-exact)
open import CA27F.Union using (Block ; names ; selected ; says ; joint)
open import CA29D.Exact using (listing-as)
open import CA15C.Finite using (val-discrete)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums)
open import CA29F.Weights using (Table)
open import CA30D.Triples using (prefixes ; module Corrected)
open import CA30E.Best using (all-pairs)
open import CA30E.Grow using (between ; named ; each ; everyone ; plan ; weights ; heaviest)
open import CA30E.Orders using (at-each ; at-everyone ; at-in-order ; singles-in-order ; pairs-in-order)
open import CA30E.OfBlocks using (same-tuples)
open import CA30E.Plan using (Plan ; in-order ; forest-of ; parts)
open import CA30E.Right using (prices ; weight-to ; weight-of ; weights-right ; greatest ; all-sound)
open import CA30R.Ledger using (larger)
open import CA31G.OfBlocks using (module Tuples)
open import CA32G.Product using (weigh ; product-mass) renaming (lower-limit to lower-of ; upper-limit to upper-of)
open import CA32G.Exact using (same-shown) renaming (limits-hold to one-holds)
open import CA33G.Exact using (products-right ; either-order ; upper-additive ; term-by-term ; only-shown)
open import CA33G.Sum using (Terms ; weighs ; map ; added ; sum-mass) renaming (upper-limit to sum-upper ; lower-by-terms to sum-lower ; upper-by-terms to by-terms)
open import CA34G.Forests renaming (Table to Kept ; tested to all-tested)

private variable
  A B X : Set
  j m n : Nat

private
  plus : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  plus refl refl = refl

  minus : {a b c d : Nat} → a ≡ b → c ≡ d → a - c ≡ b - d
  minus refl refl = refl

------------------------------------------------------------------------
-- 1. THE TABLE. Blocks that show the same tuples have the same entry, so the order of the members doesn't matter.

module _ {j : Nat} (f : Block j → X) (alike : (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → f a ≡ f b) where
  private
    joined : (a b : Block j) {v : Val j} → Shows a v → Shows b v → Shows (joint a b) v
    joined a b p q = snd (joint-exact a b _) (p , q)
    left : (a b : Block j) {v : Val j} → Shows (joint a b) v → Shows a v
    left a b s = fst (fst (joint-exact a b _) s)
    right : (a b : Block j) {v : Val j} → Shows (joint a b) v → Shows b v
    right a b s = snd (fst (joint-exact a b _) s)

    -- Pairs of the members under a function g of two, that is alike too
    pairs-hold : (g : Block j → Block j → X) (h : Block j → X) → ((a : Block j) → g a a ≡ h a) → ((a b : Block j) → g a b ≡ g b a)
               → (as : Family (Block j) n) (a b : Var n) → pair-at (each h as) (pairs-of g as) a b ≡ g (at as a) (at as b)
    pairs-hold {n = suc n} g h d s (as , a) (inl _) (inl _) = sym (d a)
    pairs-hold {n = suc n} g h d s (as , a) (inl _) (inr y) = trans (at-each (λ b → g b a) as y) (s (at as y) a)
    pairs-hold {n = suc n} g h d s (as , a) (inr x) (inl _) = at-each (λ b → g b a) as x
    pairs-hold {n = suc n} g h d s (as , a) (inr x) (inr y) = pairs-hold g h d s as x y

    itself : (a : Block j) → f (joint a a) ≡ f a
    itself a = alike _ _ λ v → left a a , λ s → joined a a s s

    turned : (a b : Block j) → f (joint a b) ≡ f (joint b a)
    turned a b = alike _ _ λ v → (λ s → joined b a (right a b s) (left a b s)) , λ s → joined a b (right b a s) (left b a s)

  pair-right : (as : Family (Block j) n) (a b : Var n) → pair-at (singles (measured f as)) (pairs (measured f as)) a b ≡ f (joint (at as a) (at as b))
  pair-right = pairs-hold (λ a b → f (joint a b)) f itself turned

  private
    -- Three members, given by how they are nested
    three-alike : (a b c d e g : Block j) → ({v : Val j} → Shows a v → Shows b v → Shows c v → (Shows d v × Shows e v) × Shows g v)
                → ({v : Val j} → Shows d v → Shows e v → Shows g v → (Shows a v × Shows b v) × Shows c v) → f (joint (joint a b) c) ≡ f (joint (joint d e) g)
    three-alike a b c d e g there back = alike _ _ λ v → turn a b c d e g there , turn d e g a b c back
      where
      turn : (a b c d e g : Block j) → ({v : Val j} → Shows a v → Shows b v → Shows c v → (Shows d v × Shows e v) × Shows g v) → {v : Val j} → Shows (joint (joint a b) c) v → Shows (joint (joint d e) g) v
      turn a b c d e g h s = let (p , q) , r = h (left a b (left (joint a b) c s)) (right a b (left (joint a b) c s)) (right (joint a b) c s) in joined (joint d e) g (joined d e p q) r

    two-of : (a b c d e : Block j) → ({v : Val j} → Shows a v → Shows b v → (Shows c v × Shows d v) × Shows e v)
           → ({v : Val j} → Shows c v → Shows d v → Shows e v → Shows a v × Shows b v) → f (joint a b) ≡ f (joint (joint c d) e)
    two-of a b c d e there back = alike _ _ λ v → (λ s → let (p , q) , r = there (left a b s) (right a b s) in joined (joint c d) e (joined c d p q) r)
      , λ s → let p , q = back (left c d (left (joint c d) e s)) (right c d (left (joint c d) e s)) (right (joint c d) e s) in joined a b p q

  triple-right : (as : Family (Block j) n) (a b c : Var n) → let t = measured f as in triple-at (singles t) (pairs t) (triples t) a b c ≡ f (joint (joint (at as a) (at as b)) (at as c))
  triple-right {n = suc n} (as , a) = by
    where
    row : (x : Var _) → at (each (λ b → f (joint b a)) as) x ≡ f (joint (at as x) a)
    row = at-each (λ b → f (joint b a)) as
    rows : (x y : Var _) → pair-at (each (λ b → f (joint b a)) as) (pairs-of (λ b c → f (joint (joint b c) a)) as) x y ≡ f (joint (joint (at as x) (at as y)) a)
    rows = pairs-hold (λ b c → f (joint (joint b c) a)) (λ b → f (joint b a))
      (λ b → sym (two-of b a b b a (λ p q → (p , p) , q) (λ p _ q → p , q))) (λ b c → three-alike b c a c b a (λ p q r → (q , p) , r) (λ p q r → (q , p) , r)) as
    by : (x y z : Var _) → let t = measured f (as , a) in triple-at (singles t) (pairs t) (triples t) x y z ≡ f (joint (joint (at (as , a) x) (at (as , a) y)) (at (as , a) z))
    by (inl _) (inl _) (inl _) = trans (sym (itself a)) (two-of a a a a a (λ p q → (p , p) , p) (λ p _ _ → p , p))
    by (inl _) (inl _) (inr z) = trans (row z) (two-of (at as z) a a a (at as z) (λ p q → (q , q) , p) (λ p _ q → q , p))
    by (inl _) (inr y) (inl _) = trans (row y) (two-of (at as y) a a (at as y) a (λ p q → (q , p) , q) (λ p q _ → q , p))
    by (inl _) (inr y) (inr z) = trans (rows y z) (three-alike (at as y) (at as z) a a (at as y) (at as z) (λ p q r → (r , p) , q) (λ p q r → (q , r) , p))
    by (inr x) (inl _) (inl _) = trans (row x) (two-of (at as x) a (at as x) a a (λ p q → (p , q) , q) (λ p q _ → p , q))
    by (inr x) (inl _) (inr z) = trans (rows x z) (three-alike (at as x) (at as z) a (at as x) a (at as z) (λ p q r → (p , r) , q) (λ p q r → (p , r) , q))
    by (inr x) (inr y) (inl _) = rows x y
    by (inr x) (inr y) (inr z) = triple-right as x y z

-- The masses in all terms
masses-right : (Ps : Terms j) (b : Block j) → masses Ps b ≡ map (λ P → product-mass P b) Ps
masses-right {j} Ps b = by (solve (names b) (says b)) refl
  where
  by : (m : Maybe (Store (names b))) → solve (names b) (says b) ≡ m → masses Ps b ≡ map (λ P → product-mass P b) Ps
  by m e with solve (names b) (says b)
  ... | nothing = refl
  ... | just σ  = products-right (names b) j σ (as-row (names b) j (selected b)) Ps

masses-alike : (Ps : Terms j) (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → masses Ps a ≡ masses Ps b
masses-alike Ps a b h = trans (masses-right Ps a) (trans (go Ps) (sym (masses-right Ps b)))
  where
  go : (Ps : Terms _) → map (λ P → product-mass P a) Ps ≡ map (λ P → product-mass P b) Ps
  go []       = refl
  go (P ∷ Ps) = cons (same-shown P a b h) (go Ps)
    where
    cons : {x y : Nat} {xs ys : List Nat} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    cons refl refl = refl

------------------------------------------------------------------------
-- 2. ONE TERM

-- These are the numbers of what `number` counts.
record Counts {j n : Nat} (number : Block j → Nat) (as : Family (Block j) n) (N : Numbers n) : Set where
  constructor counts
  field
    ones   : (a : Var n) → one N a ≡ number (at as a)
    twos   : (a b : Var n) → two N a b ≡ number (joint (at as a) (at as b))
    threes : (a b c : Var n) → three N a b c ≡ number (joint (joint (at as a) (at as b)) (at as c))

module _ {j n : Nat} (number : Block j → Nat) (alike : (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → number a ≡ number b)
         (as : Family (Block j) n) (N : Numbers n) (C : Counts number as N) where
  open Counts C
  open Corrected joint number using (over ; with-edge ; corrected) renaming (triples to three-sum)
  open Sums joint number using (edges ; at-most ; with-parent) renaming (singles to one-sum ; pairs to pair-sum ; with-each to each-sum)

  private
    symmetric : (a b : Block j) → number (joint a b) ≡ number (joint b a)
    symmetric a b = alike _ _ λ v → turn a b v , turn b a v
      where
      turn : (a b : Block j) (v : Val j) → Shows (joint a b) v → Shows (joint b a) v
      turn a b v s = let p , q = fst (joint-exact a b v) s in snd (joint-exact b a v) (q , p)

    -- The members ys are those with the names ps.
    Named : Family (Block j) m → Family (Var n) m → Set
    Named {m} ys ps = (v : Var m) → at ys v ≡ at as (at ps v)

    two-named : {x y : Block j} (a b : Var n) → x ≡ at as a → y ≡ at as b → two N a b ≡ number (joint x y)
    two-named a b refl refl = twos a b

    three-named : {x y z : Block j} (a b c : Var n) → x ≡ at as a → y ≡ at as b → z ≡ at as c → three N a b c ≡ number (joint (joint x y) z)
    three-named a b c refl refl refl = threes a b c

    singles-hold : (ys : Family (Block j) m) (ps : Family (Var n) m) → Named ys ps → all-singles N ps ≡ one-sum ys
    singles-hold {m = zero}  _        _        h = refl
    singles-hold {m = suc m} (ys , y) (ps , p) h = plus (singles-hold ys ps (λ v → h (inr v))) (trans (ones p) (cong number (sym (h (inl tt)))))

    each-hold : (ys : Family (Block j) m) (ps : Family (Var n) m) (y : Block j) (p : Var n) → Named ys ps → y ≡ at as p → with-each N ps p ≡ each-sum ys y
    each-hold {m = zero}  _        _        y p h e = refl
    each-hold {m = suc m} (ys , x) (ps , q) y p h e = plus (each-hold ys ps y p (λ v → h (inr v)) e) (two-named q p (h (inl tt)) e)

    pairs-hold : (ys : Family (Block j) m) (ps : Family (Var n) m) → Named ys ps → each-pair N ps ≡ pair-sum ys
    pairs-hold {m = zero}  _        _        h = refl
    pairs-hold {m = suc m} (ys , y) (ps , p) h = plus (pairs-hold ys ps (λ v → h (inr v))) (each-hold ys ps y p (λ v → h (inr v)) (h (inl tt)))

    edges-hold : (F : Forest m) (ys : Family (Block j) m) (ps : Family (Var n) m) → Named ys ps → on-edges N F ps ≡ edges F ys
    edges-hold {m = zero}  _       _        _        h = refl
    edges-hold {m = suc m} (F , o) (ys , y) (ps , p) h = plus (edges-hold F ys ps (λ v → h (inr v))) (by o)
      where
      by : (o : Maybe (Var m)) → on-edge N o ps p ≡ with-parent o ys y
      by nothing  = refl
      by (just i) = two-named (at ps i) p (h (inr i)) (h (inl tt))

    over-hold : (F : Forest m) (ys : Family (Block j) m) (ps : Family (Var n) m) (y : Block j) (p : Var n) → Named ys ps → y ≡ at as p → edges-with N F ps p ≡ over F ys y
    over-hold {m = zero}  _       _        _        y p h e = refl
    over-hold {m = suc m} (F , o) (ys , x) (ps , q) y p h e = plus (over-hold F ys ps y p (λ v → h (inr v)) e) (by o)
      where
      by : (o : Maybe (Var m)) → edge-with N o ps q p ≡ with-edge o ys x y
      by nothing  = refl
      by (just i) = three-named (at ps i) q p (h (inr i)) (h (inl tt)) e

    triples-hold : (F : Forest m) (ys : Family (Block j) m) (ps : Family (Var n) m) → Named ys ps → on-triples N F ps ≡ three-sum (prefixes F) ys
    triples-hold {m = zero}  _       _        _        h = refl
    triples-hold {m = suc m} (F , _) (ys , y) (ps , p) h = plus (triples-hold F ys ps (λ v → h (inr v))) (over-hold F ys ps y p (λ v → h (inr v)) (h (inl tt)))

    all-named : Named as (everyone n)
    all-named v = cong (at as) (sym (at-everyone n v))

  -- The limits along a plan are CA30D's and CA29D's for the members in its order. Singles and pairs are the same in each order.
  module _ (P : Plan 0 n) where
    private
      ys = in-order P as
      ones-kept : all-singles N (everyone n) ≡ one-sum ys
      ones-kept = trans (singles-hold as (everyone n) all-named) (sym (singles-in-order joint number P as))

    lower-is : lower N P ≡ corrected (prefixes (forest-of P)) ys
    lower-is = minus (plus ones-kept (triples-hold (forest-of P) ys (in-order P (everyone n)) (at-in-order P as)))
                     (trans (pairs-hold as (everyone n) all-named) (sym (pairs-in-order joint number symmetric P as)))

    upper-is : upper N P ≡ at-most (forest-of P) ys
    upper-is = minus ones-kept (edges-hold (forest-of P) ys (in-order P (everyone n)) (at-in-order P as))

  private
    two-symmetric : (a b : Var n) → two N a b ≡ two N b a
    two-symmetric a b = trans (twos a b) (trans (symmetric (at as a) (at as b)) (sym (twos b a)))

    -- What a plan's edges weigh is CA30E's weight.
    weigh-same : (F : Forest m) (ps : Family (Var n) m) → on-edges N F ps ≡ parts (prices (two N) F ps)
    weigh-same {m = zero}  _       _        = refl
    weigh-same {m = suc m} (F , o) (ps , p) = plus (weigh-same F ps) (by o)
      where
      by : (o : Maybe (Var m)) → on-edge N o ps p ≡ weight-to (two N) o ps p
      by nothing  = refl
      by (just i) = refl

    less-off : (s a b : Nat) → a ≤ b → (s - b) ≤ (s - a)
    less-off s       zero    zero    l = ≤-refl s
    less-off zero    zero    (suc b) l = tt
    less-off (suc s) zero    (suc b) l = ≤-trans (s - b) s (suc s) (less-off s zero b tt) (up s)
      where
      up : (s : Nat) → s ≤ suc s
      up zero    = tt
      up (suc s) = up s
    less-off zero    (suc a) (suc b) l = tt
    less-off (suc s) (suc a) (suc b) l = less-off s a b l

  -- With the test, no plan gives a lower upper limit than the forest that is chosen for these numbers.
  own-least : heaviest (grown-for N) ≡ true → (Q : Plan 0 n) → highest (own N) ≤ upper N Q
  own-least yes Q = less-off (all-singles N (everyone n)) (on-edges N (forest-of Q) (in-order Q (everyone n))) (on-edges N (forest-of G) (in-order G (everyone n)))
    (subst (_≤ on-edges N (forest-of G) (in-order G (everyone n))) (sym (weigh-same (forest-of Q) _))
      (subst (weight-of (two N) Q ≤_) (sym (trans (weigh-same (forest-of G) _) (sym (cong parts (fst (weights-right (two N) two-symmetric (all-pairs n) es sound))))))
        (greatest (two N) two-symmetric (all-pairs n) es sound yes Q)))
    where
    G  = plan (grown-for N)
    es = between (two N) (named n)
    sound = all-sound (two N) two-symmetric (two N) λ a b → ≤-refl (two N a b)

------------------------------------------------------------------------
-- 3. ALL TERMS

private
  larger-is : (a b : Nat) (P : Nat → Set) → P a → P b → P (larger a b)
  larger-is a b P p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → P (choose c b a)
    by true  = q
    by false = p

  smaller-is : (a b : Nat) (P : Nat → Set) → P a → P b → P (smaller a b)
  smaller-is a b P p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → P (choose c a b)
    by true  = p
    by false = q

  less-one : (a b : Nat) → suc b ≤ a → b ≤ a
  less-one (suc a) zero    l = tt
  less-one (suc a) (suc b) l = less-one a b l

  larger-both : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-both a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (c : Bool) → Means a b c → (a ≤ choose c b a) × (b ≤ choose c b a)
    by true  t = t , ≤-refl b
    by false t = ≤-refl a , less-one a b t

-- What is known of each term, for the added limits
data Each {j : Nat} (G : Table j → Limits → Set) : Terms j → Limits → Set where
  none     : Each G [] (from-to 0 0)
  one-more : {P : Table j} {Ps : Terms j} {p q : Limits} → G P p → Each G Ps q → Each G (P ∷ Ps) (p and q)

module _ {j n : Nat} (as : Family (Block j) n) where

  private
    -- What `from` picks out of an entry is the entry for the terms Qs.
    Picks : Terms j → Terms j → (List Nat → List Nat) → Set
    Picks Ps Qs from = (b : Block j) → from (masses Ps b) ≡ map (λ P → product-mass P b) Qs

    counted : (Ps : Terms j) (P : Table j) (Qs : Terms j) (from : List Nat → List Nat) → Picks Ps (P ∷ Qs) from → Counts (product-mass P) as (read (λ ks → first (from ks)) (known Ps as))
    counted Ps P Qs from h = counts
      (λ a → trans (cong (λ ks → first (from ks)) (at-each (masses Ps) as a)) (cong first (h (at as a))))
      (λ a b → trans (cong (λ ks → first (from ks)) (pair-right (masses Ps) (masses-alike Ps) as a b)) (cong first (h (joint (at as a) (at as b)))))
      (λ a b c → trans (cong (λ ks → first (from ks)) (triple-right (masses Ps) (masses-alike Ps) as a b c)) (cong first (h (joint (joint (at as a) (at as b)) (at as c)))))

  -- A way that is right for the numbers of each term, with CA30E's test or without it
  each-term : (Ps : Terms j) {G : Table j → Limits → Set} (f : Numbers n → Limits) → ((P : Table j) (N : Numbers n) → Counts (product-mass P) as N → G P (f N)) → Each G Ps (for-each (length Ps) f (λ ks → ks) (known Ps as))
  each-term Ps {G} f g = go Ps (λ ks → ks) (masses-right Ps)
    where
    go : (Qs : Terms j) (from : List Nat → List Nat) → Picks Ps Qs from → Each G Qs (for-each (length Qs) f from (known Ps as))
    go []       from h = none
    go (P ∷ Qs) from h = one-more (g P _ (counted Ps P Qs from h)) (go Qs (λ ks → rest (from ks)) (λ b → cong rest (h b)))

  each-tested : (Ps : Terms j) {G : Table j → Limits → Set} (f : Numbers n → Limits) → ((P : Table j) (N : Numbers n) → Counts (product-mass P) as N → heaviest (grown-for N) ≡ true → G P (f N))
              → all-tested (length Ps) (λ ks → ks) (known Ps as) ≡ true → Each G Ps (for-each (length Ps) f (λ ks → ks) (known Ps as))
  each-tested Ps {G} f g = go Ps (λ ks → ks) (masses-right Ps)
    where
    split : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
    split true true _ = refl , refl
    go : (Qs : Terms j) (from : List Nat → List Nat) → Picks Ps Qs from → all-tested (length Qs) from (known Ps as) ≡ true → Each G Qs (for-each (length Qs) f from (known Ps as))
    go []       from h y = none
    go (P ∷ Qs) from h y = let y₁ , y₂ = split _ _ y in one-more (g P _ (counted Ps P Qs from h) y₁) (go Qs (λ ks → rest (from ks)) (λ b → cong rest (h b)) y₂)

  ----------------------------------------------------------------------
  -- The mass of the union lies between the added limits.

  module _ (us : List (Val j)) (U : (P : Table j) → Lists (Tuples.Some (weigh j P) as) us) where

    Holds : Table j → Limits → Set
    Holds P l = (lowest l ≤ total (weigh j P) us) × (total (weigh j P) us ≤ highest l)

    along-holds : (Q : Plan 0 n) (P : Table j) (N : Numbers n) → Counts (product-mass P) as N → Holds P (along Q N)
    along-holds Q P N C = subst (_≤ total (weigh j P) us) (sym (lower-is (product-mass P) (same-shown P) as N C Q)) (fst H) , subst (total (weigh j P) us ≤_) (sym (upper-is (product-mass P) (same-shown P) as N C Q)) (snd H)
      where H = one-holds P (in-order Q as) (forest-of Q) us (listing-as (val-discrete j) us (λ v → snd (same-tuples Q as v) , fst (same-tuples Q as v)) (U P))

    better-holds : (P : Table j) (p q : Limits) → Holds P p → Holds P q → Holds P (better p q)
    better-holds P p q (a , b) (c , d) = larger-is (lowest p) (lowest q) (_≤ total (weigh j P) us) a c , smaller-is (highest p) (highest q) (total (weigh j P) us ≤_) b d

    added-hold : {Ps : Terms j} {l : Limits} → Each Holds Ps l → (lowest l ≤ added (map (λ P → total (weigh j P) us) Ps)) × (added (map (λ P → total (weigh j P) us) Ps) ≤ highest l)
    added-hold none = tt , tt
    added-hold (one-more {P = P} {Ps = Ps} {p = p} {q = q} (a , b) es) = let c , d = added-hold es ; w = total (weigh j P) us ; r = added (map (λ P → total (weigh j P) us) Ps) in
      ≤-plus (lowest p) w (lowest q) r a c , ≤-plus w (highest p) r (highest q) b d

  private
    -- For any list of the union's tuples and any way that is right for each term
    enclosed : (Ps : Terms j) (us : List (Val j)) (U : Lists (Tuples.Some (weighs j Ps) as) us) (f : Numbers n → Limits) → ((P : Table j) (N : Numbers n) → Counts (product-mass P) as N → Holds us (λ _ → U) P (f N))
             → let l = for-each (length Ps) f (λ ks → ks) (known Ps as) in (lowest l ≤ total (weighs j Ps) us) × (total (weighs j Ps) us ≤ highest l)
    enclosed Ps us U f h = let a , b = added-hold us (λ _ → U) (each-term Ps f h) ; e = either-order Ps us ; l = for-each (length Ps) f (λ ks → ks) (known Ps as) in subst (lowest l ≤_) e a , subst (_≤ highest l) e b

  Encloses : Way → Set
  Encloses way = (Ps : Terms j) (us : List (Val j)) → Lists (Tuples.Some (weighs j Ps) as) us → (lowest (limits-by way Ps as) ≤ total (weighs j Ps) us) × (total (weighs j Ps) us ≤ highest (limits-by way Ps as))

  -- THE ADDED LIMITS ENCLOSE THE MASS, in each way.
  ENCLOSES : Encloses shared × (Encloses separate × (Encloses both × Encloses cheap))
  ENCLOSES = by-shared , by-separate , (λ Ps us U → let Q = shared-plan (known Ps as) in enclosed Ps us U _ (λ P N C →
      better-holds us (λ _ → U) P (along Q N) (own N) (along-holds us (λ _ → U) Q P N C) (along-holds us (λ _ → U) _ P N C)))
    , λ Ps us U → fst (by-shared Ps us U) , snd (by-separate Ps us U)
    where
    by-shared : Encloses shared
    by-shared Ps us U = enclosed Ps us U _ (along-holds us (λ _ → U) (shared-plan (known Ps as)))
    by-separate : Encloses separate
    by-separate Ps us U = enclosed Ps us U _ (λ P N → along-holds us (λ _ → U) _ P N)

  -- With one plan for all terms, these are CA33G's added limits for the members in its order.
  one-plan : (Ps : Terms j) (Q : Plan 0 n) → let l = with-plan (length Ps) (known Ps as) Q in (lowest l ≡ sum-lower Ps (forest-of Q) (in-order Q as)) × (highest l ≡ sum-upper Ps (forest-of Q) (in-order Q as))
  one-plan Ps Q = let a , b = add (each-term Ps (along Q) (λ P N C → lower-is (product-mass P) (same-shown P) as N C Q , upper-is (product-mass P) (same-shown P) as N C Q)) in a , trans b (sym (upper-additive (forest-of Q) (in-order Q as) Ps))
    where
    add : {Ps : Terms j} {l : Limits} → Each (λ P l → (lowest l ≡ lower-of P (forest-of Q) (in-order Q as)) × (highest l ≡ upper-of P (forest-of Q) (in-order Q as))) Ps l
        → (lowest l ≡ sum-lower Ps (forest-of Q) (in-order Q as)) × (highest l ≡ by-terms Ps (forest-of Q) (in-order Q as))
    add none                  = refl , refl
    add (one-more (a , b) es) = let c , d = add es in plus a c , plus b d

  ----------------------------------------------------------------------
  -- 4. COMPARED

  -- With the test, no single forest for all terms has a lower upper limit than the separate forests, not even the best one.
  never-above : (Ps : Terms j) → all-tested (length Ps) (λ ks → ks) (known Ps as) ≡ true → (Q : Plan 0 n) → highest (limits-by separate Ps as) ≤ sum-upper Ps (forest-of Q) (in-order Q as)
  never-above Ps yes Q = subst (highest (limits-by separate Ps as) ≤_) (sym (upper-additive (forest-of Q) (in-order Q as) Ps))
      (add (each-tested Ps own (λ P N C y → subst (highest (own N) ≤_) (upper-is (product-mass P) (same-shown P) as N C Q) (own-least (product-mass P) (same-shown P) as N C y Q)) yes))
    where
    add : {Ps : Terms j} {l : Limits} → Each (λ P l → highest l ≤ upper-of P (forest-of Q) (in-order Q as)) Ps l → highest l ≤ by-terms Ps (forest-of Q) (in-order Q as)
    add none = tt
    add (one-more {P = P} {Ps = Ps} {p = p} {q = q} a es) = ≤-plus (highest p) (upper-of P (forest-of Q) (in-order Q as)) (highest q) (by-terms Ps (forest-of Q) (in-order Q as)) a (add es)

  -- The shared forest is a best one for all terms together, with the test for the added numbers.
  shared-best : (Ps : Terms j) → heaviest (grown-for (read added (known Ps as))) ≡ true → let S = shared-plan (known Ps as) in
                (Q : Plan 0 n) → sum-upper Ps (forest-of S) (in-order S as) ≤ sum-upper Ps (forest-of Q) (in-order Q as)
  shared-best Ps yes Q = subst (_≤ sum-upper Ps (forest-of Q) (in-order Q as)) (upper-is (sum-mass Ps) (only-shown Ps) as N C S)
      (subst (highest (own N) ≤_) (upper-is (sum-mass Ps) (only-shown Ps) as N C Q) (own-least (sum-mass Ps) (only-shown Ps) as N C yes Q))
    where
    N = read added (known Ps as)
    S = shared-plan (known Ps as)
    is : (b : Block j) → added (masses Ps b) ≡ sum-mass Ps b
    is b = trans (cong added (masses-right Ps b)) (sym (term-by-term Ps b))
    C : Counts (sum-mass Ps) as N
    C = counts (λ a → trans (cong added (at-each (masses Ps) as a)) (is (at as a)))
               (λ a b → trans (cong added (pair-right (masses Ps) (masses-alike Ps) as a b)) (is (joint (at as a) (at as b))))
               (λ a b c → trans (cong added (triple-right (masses Ps) (masses-alike Ps) as a b c)) (is (joint (joint (at as a) (at as b)) (at as c))))

-- The better limit of each term is never worse than either way, in both directions and without any test.
module _ {n : Nat} where
  Within : (p q : Limits) → Set
  Within p q = (lowest q ≤ lowest p) × (highest p ≤ highest q)

  private
    within : (k : Nat) (f g : Numbers n → Limits) → ((N : Numbers n) → Within (f N) (g N)) → (from : List Nat → List Nat) (t : Kept (List Nat) n) → Within (for-each k f from t) (for-each k g from t)
    within zero    f g h from t = tt , tt
    within (suc k) f g h from t = ≤-plus (lowest (g N)) (lowest (f N)) (lowest (r g)) (lowest (r f)) (fst (h N)) (fst R) , ≤-plus (highest (f N)) (highest (g N)) (highest (r f)) (highest (r g)) (snd (h N)) (snd R)
      where
      N = read (λ ks → first (from ks)) t
      R = within k f g h (λ ks → rest (from ks)) t
      r : (Numbers n → Limits) → Limits
      r f = for-each k f (λ ks → rest (from ks)) t

    smaller-both : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
    smaller-both a b = smaller-fits a b (smaller a b) (≤-refl (smaller a b))

  both-within : (k : Nat) (t : Kept (List Nat) n) → Within (both k t) (shared k t) × Within (both k t) (separate k t)
  both-within k t = within k _ _ (λ N → fst (larger-both (lowest (along Q N)) (lowest (own N))) , fst (smaller-both (highest (along Q N)) (highest (own N)))) _ t
                  , within k _ _ (λ N → snd (larger-both (lowest (along Q N)) (lowest (own N))) , snd (smaller-both (highest (along Q N)) (highest (own N)))) _ t
    where Q = shared-plan t
