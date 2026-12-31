{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36G, the theorems. An item without a mass changes no row (1). So each budget of CA35G's agenda has the rows that the sparse one has after
-- as many triples as could have a mass, and the other way round (2). Everything that CA35G proves at any budget and at the end then holds here, for the
-- same rows and with fewer solves (4).
module CA36G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA13H.Language using (Val ; Var)
open import CA18H.Lists using (total)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; ≤-more ; +-zero ; +-comm ; plus)
open import CA27F.Exact using (Shows ; Lists ; joint-exact ; shown ; shown-lists)
open import CA27F.Union using (Block ; joint)
open import CA29D.Forest using (Family ; at)
open import CA29F.Weights using (Table)
open import CA30E.Grow using (plan ; everyone)
open import CA30R.Ledger using (larger)
open import CA30E.Plan using (Plan ; in-order ; forest-of)
open import CA31G.OfBlocks using (module Tuples)
open import CA32G.Exact using (PRODUCT)
open import CA32G.Product using (weigh ; product-mass)
open import CA33G.Sum using (Terms ; weighs ; map) renaming (upper-limit to sum-upper)
open import CA34G.Exact using (pair-right ; triple-right ; masses-alike ; masses-right)
open import CA34G.Forests renaming (Table to Kept ; tested to all-tested)
open import CA35G.Exact
open import CA35G.Refining
open import CA36G.Kept
open import CA36G.Sparse

private variable
  j m n : Nat

------------------------------------------------------------------------
-- 1. A list of masses that are all 0 adds nothing.

private
  times-zero : (s : Nat) → s * 0 ≡ 0
  times-zero zero    = refl
  times-zero (suc s) = times-zero s

  firsts : (ks : List Nat) → no-mass ks ≡ true → first ks ≡ 0
  firsts []            e = refl
  firsts (zero ∷ ks)   e = refl
  firsts (suc _ ∷ ks) ()

  rests : (ks : List Nat) → no-mass ks ≡ true → no-mass (rest ks) ≡ true
  rests []            e = refl
  rests (zero ∷ ks)   e = e
  rests (suc _ ∷ ks) ()

  nothing-more : (a s k : Nat) → k ≡ 0 → a + s * k ≡ a
  nothing-more a s .0 refl = trans (cong (a +_) (times-zero s)) (+-zero a)

  same-row : {o t s s′ w w′ u : Nat} {rs ss : List Row} → s ≡ s′ → w ≡ w′ → rs ≡ ss → row o t s w u ∷ rs ≡ row o t s′ w′ u ∷ ss
  same-row refl refl refl = refl

NOTHING-ADDED : (s : Nat) (us ks : List Nat) → no-mass ks ≡ true → (rs : List Row) → add-to s us ks rs ≡ rs
NOTHING-ADDED s us ks e []       = refl
NOTHING-ADDED s us ks e (r ∷ rs) = same-row (nothing-more (by-shared r) s (first ks) (firsts ks e)) (nothing-more (by-own r) (first us) (first ks) (firsts ks e)) (NOTHING-ADDED s (rest us) (rest ks) (rests ks e) rs)

------------------------------------------------------------------------
-- 2. BUDGETS SIDE BY SIDE

-- Of the first g items, so many are kept. That is what they cost if the free ones aren't solved.
kept-in : Kept (List Nat) n → Nat → List (Item n) → Nat
kept-in t zero    is       = 0
kept-in t (suc g) []       = 0
kept-in t (suc g) (i ∷ is) = by (stays t i)
  where
  by : Bool → Nat
  by true  = suc (kept-in t g is)
  by false = kept-in t g is

-- So many items have to be done for h that are kept. If there aren't so many, all of them.
reach : Kept (List Nat) n → Nat → List (Item n) → Nat
reach t zero    is       = 0
reach t (suc h) []       = 0
reach t (suc h) (i ∷ is) = by (stays t i)
  where
  by : Bool → Nat
  by true  = suc (reach t h is)
  by false = suc (reach t (suc h) is)

kept-less : (t : Kept (List Nat) n) (g : Nat) (is : List (Item n)) → kept-in t g is ≤ g
kept-less t zero    is       = tt
kept-less t (suc g) []       = tt
kept-less t (suc g) (i ∷ is) with stays t i
... | true  = kept-less t g is
... | false = ≤-trans (kept-in t g is) g (suc g) (kept-less t g is) (one-less g)
  where
  one-less : (g : Nat) → g ≤ suc g
  one-less zero    = tt
  one-less (suc g) = one-less g

module Same {n : Nat} (t : Kept (List Nat) n) (value : Three n → List Nat) (nothing-in : (w : Three n) → worth t w ≡ false → no-mass (value w) ≡ true) where

  private
    no-change : (i : Item n) → stays t i ≡ false → (rs : List Row) → worked value i rs ≡ rs
    no-change i e = NOTHING-ADDED (first (uses i)) (rest (uses i)) (value (who i)) (nothing-in (who i) e)

    -- What was spent before doesn't matter for the rows.
    any-spent : (g : Nat) (rs : List Row) (is : List (Item n)) (d d′ : Nat) → rows (refine value g (state rs is d)) ≡ rows (refine value g (state rs is d′))
    any-spent zero    rs is       d d′ = refl
    any-spent (suc g) rs []       d d′ = refl
    any-spent (suc g) rs (i ∷ is) d d′ = any-spent g (worked value i rs) is (suc d) (suc d′)

  -- After g items of CA35G's list there are the same rows as after those of them that are kept.
  FEWER : (g : Nat) (rs : List Row) (is : List (Item n)) (d : Nat) → rows (refine value g (state rs is d)) ≡ rows (refine value (kept-in t g is) (state rs (kept-only t is) d))
  FEWER zero    rs is       d = refl
  FEWER (suc g) rs []       d = refl
  FEWER (suc g) rs (i ∷ is) d with stays t i in e
  ... | true  = FEWER g (worked value i rs) is (suc d)
  ... | false = trans (cong (λ rs → rows (refine value g (state rs is (suc d)))) (no-change i e rs)) (trans (any-spent g rs is (suc d) d) (FEWER g rs is d))

  -- And after h of those that are kept there are the same rows as after a longer budget of all.
  REACHED : (h : Nat) (rs : List Row) (is : List (Item n)) (d : Nat) → rows (refine value h (state rs (kept-only t is) d)) ≡ rows (refine value (reach t h is) (state rs is d))
  REACHED zero    rs is       d = refl
  REACHED (suc h) rs []       d = refl
  REACHED (suc h) rs (i ∷ is) d with stays t i in e
  ... | true  = REACHED h (worked value i rs) is (suc d)
  ... | false = trans (REACHED (suc h) rs is d) (trans (any-spent (reach t (suc h) is) rs is d (suc d)) (cong (λ rs → rows (refine value (reach t (suc h) is) (state rs is (suc d)))) (sym (no-change i e rs))))

  -- The whole of either list
  all-kept : (is : List (Item n)) → kept-in t (size is) is ≡ size (kept-only t is)
  all-kept []       = refl
  all-kept (i ∷ is) with stays t i
  ... | true  = cong suc (all-kept is)
  ... | false = all-kept is

  -- A sum along the forests that sees no mass in what is free is the same for both.
  same-amount : (c : List Nat → Nat) (v : Three n → Nat) → ((w : Three n) → worth t w ≡ false → v w ≡ 0) → (is : List (Item n)) → amount c v (kept-only t is) ≡ amount c v is
  same-amount c v z []       = refl
  same-amount c v z (i ∷ is) with stays t i in e
  ... | true  = cong (c (uses i) * v (who i) +_) (same-amount c v z is)
  ... | false = trans (same-amount c v z is) (sym (trans (cong (λ k → c (uses i) * k + amount c v is) (z (who i) e)) (cong (_+ amount c v is) (times-zero (c (uses i))))))

------------------------------------------------------------------------
-- 3. A TRIPLE WITH AN EMPTY PAIR IS EMPTY, term by term.

private
  none-in-list : (f : Val j → Nat) (vs : List (Val j)) → total f vs ≡ 0 → (v : Val j) → v ∈ vs → f v ≡ 0
  none-in-list f []       e v ()
  none-in-list f (x ∷ vs) e v (inl p) = trans (cong f (sym p)) (zero-left (f x) (total f vs) e)
    where
    zero-left : (a b : Nat) → a + b ≡ 0 → a ≡ 0
    zero-left zero    b e = refl
    zero-left (suc a) b ()
  none-in-list f (x ∷ vs) e v (inr m) = none-in-list f vs (zero-right (f x) (total f vs) e) v m
    where
    zero-right : (a b : Nat) → a + b ≡ 0 → b ≡ 0
    zero-right zero    b e = e
    zero-right (suc a) b ()

  all-none : (f : Val j → Nat) (vs : List (Val j)) → ((v : Val j) → v ∈ vs → f v ≡ 0) → total f vs ≡ 0
  all-none f []       h = refl
  all-none f (x ∷ vs) h = trans (cong (_+ total f vs) (h x (inl refl))) (all-none f vs λ v m → h v (inr m))

-- What is within a block without a mass has none either.
within-none : (P : Table j) (a b : Block j) → ((v : Val j) → Shows b v → Shows a v) → product-mass P a ≡ 0 → product-mass P b ≡ 0
within-none {j} P a b h e = trans (PRODUCT P b) (all-none (weigh j P) (shown b) λ v m → none-in-list (weigh j P) (shown a) (trans (sym (PRODUCT P a)) e) v (snd (snd (shown-lists a) v) (h v (fst (snd (shown-lists b) v) m))))

WITHIN : (Ps : Terms j) (a b : Block j) → ((v : Val j) → Shows b v → Shows a v) → no-mass (masses Ps a) ≡ true → no-mass (masses Ps b) ≡ true
WITHIN Ps a b h e = subst (λ ks → no-mass ks ≡ true) (sym (masses-right Ps b)) (go Ps (subst (λ ks → no-mass ks ≡ true) (masses-right Ps a) e))
  where
  join : (k : Nat) (ks : List Nat) → k ≡ 0 → no-mass ks ≡ true → no-mass (k ∷ ks) ≡ true
  join .0 ks refl e = e
  go : (Qs : Terms _) → no-mass (map (λ P → product-mass P a) Qs) ≡ true → no-mass (map (λ P → product-mass P b) Qs) ≡ true
  go []       e = refl
  go (P ∷ Qs) e = join (product-mass P b) (map (λ P → product-mass P b) Qs) (within-none P a b h (firsts (product-mass P a ∷ map (λ P → product-mass P a) Qs) e)) (go Qs (rests (product-mass P a ∷ map (λ P → product-mass P a) Qs) e))

FREE-IS-EMPTY : (Ps : Terms j) (as : Family (Block j) n) (w : Three n) → worth (known Ps as) w ≡ false → no-mass (mass-of Ps as w) ≡ true
FREE-IS-EMPTY {j} Ps as w@(three-of a b c) e = by (empty-pair t a b) refl (empty-pair t a c) refl (empty-pair t b c) refl (is-free (free t w) e)
  where
  t = known Ps as
  A = at as a
  B = at as b
  C = at as c
  is-free : (d : Bool) → if-so d false true ≡ false → d ≡ true
  is-free true  _ = refl
  is-free false ()
  pair-empty : (x y : Var _) → empty-pair t x y ≡ true → no-mass (masses Ps (joint (at as x) (at as y))) ≡ true
  pair-empty x y = subst (λ ks → no-mass ks ≡ true) (pair-right (masses Ps) (masses-alike Ps) as x y)
  shows : (v : Val j) → Shows (joint (joint A B) C) v → (Shows A v × Shows B v) × Shows C v
  shows v s = let p , r = fst (joint-exact (joint A B) C v) s in fst (joint-exact A B v) p , r
  by : (d : Bool) → empty-pair t a b ≡ d → (f : Bool) → empty-pair t a c ≡ f → (g : Bool) → empty-pair t b c ≡ g → if-so d true (if-so f true g) ≡ true → no-mass (mass-of Ps as w) ≡ true
  by true  p f     q g     r _ = WITHIN Ps (joint A B) (joint (joint A B) C) (λ v s → fst (fst (joint-exact (joint A B) C v) s)) (pair-empty a b p)
  by false p true  q g     r _ = WITHIN Ps (joint A C) (joint (joint A B) C) (λ v s → let (x , _) , z = shows v s in snd (joint-exact A C v) (x , z)) (pair-empty a c q)
  by false p false q true  r _ = WITHIN Ps (joint B C) (joint (joint A B) C) (λ v s → let (_ , y) , z = shows v s in snd (joint-exact B C v) (y , z)) (pair-empty b c r)
  by false p false q false r ()

------------------------------------------------------------------------
-- 4. FOR BLOCKS

module _ {j n : Nat} (Ps : Terms j) (as : Family (Block j) n) where
  private
    t     = known Ps as
    value = mass-of Ps as
    items = ahead (begun Ps as)
    open Same t value (FREE-IS-EMPTY Ps as)

  open Budgets value using () renaming (SPLIT to SPLIT-ANY ; MONOTONE to MONOTONE-ANY ; CHARGE to CHARGE-ANY)

  -- The agenda has CA35G's triples in the same order, without those that have an empty pair.
  THE-SAME-BUT-FREE : ahead (started Ps as) ≡ kept-only t (ahead (begun Ps as))
  THE-SAME-BUT-FREE = SAME-LIST t (shared-plan t ∷ own-plans (length Ps) (λ ks → ks) t)

  -- After so many triples, each of which can have a mass
  now-after : Nat → State n
  now-after h = refine value h (started Ps as)

  -- CA35G after g triples, free ones among them, and here after those that aren't free: the same rows, so the same limits
  SAME-FOR-LESS : (g : Nat) → rows (after Ps as g) ≡ rows (now-after (kept-in t g items))
  SAME-FOR-LESS g = trans (FEWER g (rows (begun Ps as)) items 0) (cong (λ is → rows (refine value (kept-in t g items) (state (rows (begun Ps as)) is 0))) (sym THE-SAME-BUT-FREE))

  AS-FAR : (h : Nat) → rows (now-after h) ≡ rows (after Ps as (reach t h items))
  AS-FAR h = trans (cong (λ is → rows (refine value h (state (rows (begun Ps as)) is 0))) THE-SAME-BUT-FREE) (REACHED h (rows (begun Ps as)) items 0)

  -- Each budget keeps or raises each lower limit, and leaves the upper ones.
  RISING : (h : Nat) (S : State n) → Rises (rows S) (rows (refine value h S))
  RISING = MONOTONE-ANY

  IN-PARTS : (g h : Nat) (S : State n) → refine value (g + h) S ≡ refine value h (refine value g S)
  IN-PARTS = SPLIT-ANY

  PAID : (h : Nat) (S : State n) → spent (refine value h S) + size (ahead (refine value h S)) ≡ spent S + size (ahead S)
  PAID = CHARGE-ANY

  -- THE SAME FINAL BOUND: CA34G's better lower limits
  SAME-END : now (rows (now-after (size (ahead (started Ps as))))) ≡ from-to (lowest (limits-by both Ps as)) (highest (limits-by separate Ps as))
  SAME-END = trans (cong now (trans (cong (λ h → rows (now-after h)) (trans (cong size THE-SAME-BUT-FREE) (sym (all-kept items)))) (sym (SAME-FOR-LESS (size items))))) (ALL-DONE Ps as)

  SAME-TOP : (h : Nat) → highest (now (rows (now-after h))) ≡ highest (limits-by separate Ps as)
  SAME-TOP h = trans (cong (λ rs → highest (now rs)) (AS-FAR h)) (TOP Ps as (reach t h items))

  NOT-ABOVE : all-tested (length Ps) (λ ks → ks) t ≡ true → (h : Nat) (Q : Plan 0 n) → highest (now (rows (now-after h))) ≤ sum-upper Ps (forest-of Q) (in-order Q as)
  NOT-ABOVE yes h Q = subst (λ rs → highest (now rs) ≤ sum-upper Ps (forest-of Q) (in-order Q as)) (sym (AS-FAR h)) (CERTIFIED Ps as yes (reach t h items) Q)

  -- THE MASS OF THE UNION is within the limits, whatever was spent.
  AROUND : (h : Nat) (us : List (Val j)) → Lists (Tuples.Some (weighs j Ps) as) us → (lowest (now (rows (now-after h))) ≤ total (weighs j Ps) us) × (total (weighs j Ps) us ≤ highest (now (rows (now-after h))))
  AROUND h us U = subst (λ rs → (lowest (now rs) ≤ total (weighs j Ps) us) × (total (weighs j Ps) us ≤ highest (now rs))) (sym (AS-FAR h)) (ENCLOSES Ps as (reach t h items) us U)

  ----------------------------------------------------------------------
  -- After `shared-first` there is at least the lower limit of the shared forest. A budget for it has only the triples that aren't free.

  private
    mass : (List Nat → List Nat) → Three n → Nat
    mass from w = first (from (value w))

    -- `from` drops the terms before this one.
    from-nothing : (from : List Nat → List Nat) → ((ks : List Nat) → no-mass ks ≡ true → no-mass (from ks) ≡ true) → (w : Three n) → worth t w ≡ false → mass from w ≡ 0
    from-nothing from z w e = firsts (from (value w)) (z (value w) (FREE-IS-EMPTY Ps as w e))

    S  = shared-plan t
    Qs = own-plans (length Ps) (λ ks → ks) t
    js = ahead (started Ps as)
    some-of = Budgets.some value

    turned : (from : List Nat → List Nat) → Alike (mass from)
    turned from = alike (λ a b c → cong (λ ks → first (from ks)) (swap (at as a) (at as b) (at as c) (at as b) (at as a) (at as c) (λ x y z → (y , x) , z) (λ x y z → (y , x) , z)))
                        (λ a b c → cong (λ ks → first (from ks)) (swap (at as a) (at as b) (at as c) (at as a) (at as c) (at as b) (λ x y z → (x , z) , y) (λ x y z → (x , z) , y)))
      where
      there : (a b c d e g : Block j) → ({v : Val j} → Shows a v → Shows b v → Shows c v → (Shows d v × Shows e v) × Shows g v) → {v : Val j} → Shows (joint (joint a b) c) v → Shows (joint (joint d e) g) v
      there a b c d e g h s = let ab , z = fst (joint-exact (joint a b) c _) s ; x , y = fst (joint-exact a b _) ab ; pq , r = h x y z in snd (joint-exact (joint d e) g _) (snd (joint-exact d e _) pq , r)
      swap : (a b c d e g : Block j) → ({v : Val j} → Shows a v → Shows b v → Shows c v → (Shows d v × Shows e v) × Shows g v)
           → ({v : Val j} → Shows d v → Shows e v → Shows g v → (Shows a v × Shows b v) × Shows c v) → masses Ps (joint (joint a b) c) ≡ masses Ps (joint (joint d e) g)
      swap a b c d e g p q = masses-alike Ps _ _ λ v → there a b c d e g p , there d e g a b c q

    -- What the shared forest has asked for is there as soon as `until-first` says so.
    shared-sum : (from : List Nat → List Nat) → ((ks : List Nat) → no-mass ks ≡ true → no-mass (from ks) ≡ true)
               → amount first (mass from) (some-of (until-first js) js) ≡ on-triples (read (λ ks → first (from ks)) t) (forest-of S) (in-order S (everyone n))
    shared-sum from z = trans (Budgets.first-done value (mass from) js) (trans (trans (cong (amount first (mass from)) THE-SAME-BUT-FREE) (same-amount first (mass from) (from-nothing from z) items))
      (trans (fst (agenda-follows (S ∷ Qs)) (mass from) (turned from)) (asked-sum (read (λ ks → first (from ks)) t) (mass from) (λ a b c → cong (λ ks → first (from ks)) (sym (triple-right (masses Ps) (masses-alike Ps) as a b c))) S)))

    less-one : (a b : Nat) → suc b ≤ a → b ≤ a
    less-one (suc a) zero    l = tt
    less-one (suc a) (suc b) l = less-one a b l

    no-less : (a b : Nat) → a ≤ larger a b
    no-less a b = by (a ≤ᵇ b) (tested a b)
      where
      by : (c : Bool) → Means a b c → a ≤ choose c b a
      by true  l = l
      by false l = ≤-refl a

    each-term : (k : Nat) (c from : List Nat → List Nat) → ((ks : List Nat) → no-mass ks ≡ true → no-mass (from ks) ≡ true)
              → lowest (for-each k (along S) from t) ≤ lowest (now (Budgets.closed value c from (some-of (until-first js) js) (first-rows (own-plans k from t) from t)))
    each-term zero    c from z = tt
    each-term (suc k) c from z = ≤-plus (lower N S) (larger x y) (lowest (for-each k (along S) (λ ks → rest (from ks)) t)) _
        (subst (_≤ larger x y) (cong (λ s → (all-singles N (everyone n) + s) - each-pair N (everyone n)) (shared-sum from z)) (no-less x y))
        (each-term k (λ us → rest (c us)) (λ ks → rest (from ks)) (λ ks e → rests (from ks) (z ks e)))
      where
      N = read (λ ks → first (from ks)) t
      x = (all-singles N (everyone n) + amount first (mass from) (some-of (until-first js) js)) - each-pair N (everyone n)
      y = (all-singles N (everyone n) + amount (λ us → first (c us)) (mass from) (some-of (until-first js) js)) - each-pair N (everyone n)

  SHARED-THERE : lowest (limits-by shared Ps as) ≤ lowest (now (rows (shared-first Ps as)))
  SHARED-THERE = subst (λ rs → lowest (limits-by shared Ps as) ≤ lowest (now rs)) (sym (Budgets.refined-rows value (until-first js) (started Ps as))) (each-term (length Ps) rest (λ ks → ks) (λ ks e → e))
