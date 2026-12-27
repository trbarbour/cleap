{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28F, the theorems. Without a unit for looking the bounds are CA25D's. Each unit keeps
-- them around the final number and never widens them, whatever order the caller has chosen. A unit
-- opens one split and starts the solver at most twice, and with one for each split that some row
-- reaches the two numbers are the final one. Answers and status of the search stay as they are.
module CA28F.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; ID ; decided ; Status ; status ; search ; _≤_)
open import CA14C.Program using (Keys)
open import CA14C.Project using (size)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Partition using (Covers ; CoversC ; Asks-only ; covers)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most ; _⊕_ ; exactly ; all-rows ; state)
open import CA23F.Numbers
open import CA23F.Sound using (Inside)
open import CA23F.Truth using (final ; by-blocks ; by-blocksC ; by-blocks-final)
open import CA25D.Direct using (starts ; startsC ; intervalC) renaming (interval to without)
open import CA25D.Exact using (weighted ; narrows ; search-state)
open import CA28F.Inspect

private variable
  A : Set

private
  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

  inside-refl : (b : Bounds) → Inside b b
  inside-refl (a to b) = ≤-refl a , ≤-refl b

  inside-trans : (b c d : Bounds) → Inside b c → Inside c d → Inside b d
  inside-trans (a to b) (a′ to b′) (a″ to b″) (p , q) (p′ , q′) = ≤-trans a″ a′ a p′ p , ≤-trans b b′ b″ q q′

  inside-⊕ : (b b′ c c′ : Bounds) → Inside b c → Inside b′ c′ → Inside (b ⊕ b′) (c ⊕ c′)
  inside-⊕ (a to b) (a′ to b′) (c to d) (c′ to d′) (p , q) (p′ , q′) = ≤-plus c a c′ a′ p p′ , ≤-plus b d b′ d′ q q′

  ⊕-assoc : (b c d : Bounds) → (b ⊕ c) ⊕ d ≡ b ⊕ (c ⊕ d)
  ⊕-assoc (a to b) (a′ to b′) (a″ to b″) = two _to_ (+-assoc a a′ a″) (+-assoc b b′ b″)

  ⊕-none : (b : Bounds) → b ⊕ (0 to 0) ≡ b
  ⊕-none (a to b) = two _to_ (+-zero a) (+-zero b)

total-++ : (xs ys : List (Piece A)) → total (xs ++ ys) ≡ total xs ⊕ total ys
total-++ []       ys = refl
total-++ (x ∷ xs) ys = trans (cong (bounds-in x ⊕_) (total-++ xs ys)) (sym (⊕-assoc (bounds-in x) (total xs) (total ys)))

------------------------------------------------------------------------
-- 1. The final number of a piece

true-of : (m : Nat) → Keys m → Piece A → Nat
true-of m ws (counted k)        = k
true-of m ws (closed _ δ i p q) = by-blocksC nothing m ws δ i p q

truth : (m : Nat) → Keys m → List (Piece A) → Nat
truth m ws []       = 0
truth m ws (x ∷ xs) = true-of m ws x + truth m ws xs

module _ (m : Nat) (ws : Keys m) where

  truth-++ : (xs ys : List (Piece A)) → truth m ws (xs ++ ys) ≡ truth m ws xs + truth m ws ys
  truth-++ []       ys = refl
  truth-++ (x ∷ xs) ys = trans (cong (true-of m ws x +_) (truth-++ xs ys)) (sym (+-assoc (true-of m ws x) _ _))

------------------------------------------------------------------------
-- 2. Without a unit for looking: CA25D

  at-first : (f : Nat) (δ : Decisions) (p : Plan A) → total (pieces m ws f δ p) ≡ without m ws f δ p
  at-first f δ (block n ks gs g) = ⊕-none _
  at-first f δ (split i p q)     = go (decided i δ) f
    where
    go : (d : Maybe Bool) (f : Nat) → total (piecesC m ws d f δ i p q) ≡ intervalC m ws d f δ i p q
    go (just false) f       = at-first f δ p
    go (just true)  f       = at-first f δ q
    go nothing      zero    = ⊕-none _
    go nothing      (suc f) = trans (total-++ (pieces m ws f ((i , false) ∷ δ) p) (pieces m ws f ((i , true) ∷ δ) q)) (two _⊕_ (at-first f _ p) (at-first f _ q))

  truth-first : (f : Nat) (δ : Decisions) (p : Plan A) → truth m ws (pieces m ws f δ p) ≡ by-blocks m ws δ p
  truth-first f δ (block n ks gs g) = trans (+-zero _) (sym (weighted m ws n δ ks gs))
  truth-first f δ (split i p q)     = go (decided i δ) f
    where
    go : (d : Maybe Bool) (f : Nat) → truth m ws (piecesC m ws d f δ i p q) ≡ by-blocksC d m ws δ i p q
    go (just false) f       = truth-first f δ p
    go (just true)  f       = truth-first f δ q
    go nothing      zero    = +-zero _
    go nothing      (suc f) = trans (truth-++ (pieces m ws f ((i , false) ∷ δ) p) (pieces m ws f ((i , true) ∷ δ) q)) (plus (truth-first f _ p) (truth-first f _ q))

------------------------------------------------------------------------
-- 3. What each closed piece keeps: its key is open, its number is right, the request covers it.

  Fits : Piece A → Set
  Fits (counted _)        = ⊤
  Fits (closed w δ i p q) = (w ≡ all-rows m ws δ) × ((decided i δ ≡ nothing) × CoversC nothing m ws δ i (tree p) (tree q))

  Fit : List (Piece A) → Set
  Fit []       = ⊤
  Fit (x ∷ xs) = Fits x × Fit xs

  fit-++ : (xs ys : List (Piece A)) → Fit xs → Fit ys → Fit (xs ++ ys)
  fit-++ []       ys h       k = k
  fit-++ (x ∷ xs) ys (h , t) k = h , fit-++ xs ys t k

  fit-first : (f : Nat) (δ : Decisions) (p : Plan A) → Covers m ws δ (tree p) → Fit (pieces m ws f δ p)
  fit-first f δ (block n ks gs g) c = tt , tt
  fit-first f δ (split i p q)     c = go (decided i δ) refl f c
    where
    go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → CoversC d m ws δ i (tree p) (tree q) → Fit (piecesC m ws d f δ i p q)
    go (just false) u f       c           = fit-first f δ p c
    go (just true)  u f       c           = fit-first f δ q c
    go nothing      u zero    c           = (refl , u , c) , tt
    go nothing      u (suc f) (_ , a , b) = fit-++ (pieces m ws f _ p) _ (fit-first f _ p a) (fit-first f _ q b)

------------------------------------------------------------------------
-- 4. Opening one piece

  -- Looking into a split is one more unit of CA25D's fuel, for this split alone.
  opened-inside : (w : Nat) (δ : Decisions) (i : ID) (p q : Plan A) → Fits (closed w δ i p q) → Inside (total (opened m ws δ i p q)) (0 to w)
  opened-inside w δ i p q (e , u , c) = subst (λ v → Inside (total (opened m ws δ i p q)) (0 to v)) (sym e)
    (subst (λ b → Inside b (0 to all-rows m ws δ)) (sym (trans (total-++ (pieces m ws 0 _ p) (pieces m ws 0 _ q)) (two _⊕_ (at-first 0 _ p) (at-first 0 _ q))))
      (subst (λ d → Inside (intervalC m ws d 1 δ i p q) (intervalC m ws d 0 δ i p q)) u (narrows m ws 0 1 δ (split i p q) (subst (λ d → CoversC d m ws δ i (tree p) (tree q)) (sym u) c))))

  open-inside : (j : Nat) (xs : List (Piece A)) → Fit xs → Inside (total (open-at m ws j xs)) (total xs)
  open-inside j       []                      h       = tt , tt
  open-inside j       (counted k ∷ xs)        (_ , t) = inside-⊕ (exactly k) (total (open-at m ws j xs)) (exactly k) (total xs) (inside-refl (exactly k)) (open-inside j xs t)
  open-inside zero    (closed w δ i p q ∷ xs) (h , t) = subst (λ b → Inside b ((0 to w) ⊕ total xs)) (sym (total-++ (opened m ws δ i p q) xs))
    (inside-⊕ (total (opened m ws δ i p q)) (total xs) (0 to w) (total xs) (opened-inside w δ i p q h) (inside-refl (total xs)))
  open-inside (suc j) (closed w δ i p q ∷ xs) (_ , t) = inside-⊕ (0 to w) (total (open-at m ws j xs)) (0 to w) (total xs) (inside-refl (0 to w)) (open-inside j xs t)

  open-truth : (j : Nat) (xs : List (Piece A)) → truth m ws (open-at m ws j xs) ≡ truth m ws xs
  open-truth j       []                      = refl
  open-truth j       (counted k ∷ xs)        = cong (k +_) (open-truth j xs)
  open-truth zero    (closed w δ i p q ∷ xs) = trans (truth-++ (opened m ws δ i p q) xs) (plus (trans (truth-++ (pieces m ws 0 _ p) (pieces m ws 0 _ q)) (plus (truth-first 0 _ p) (truth-first 0 _ q))) refl)
  open-truth (suc j) (closed w δ i p q ∷ xs) = cong (by-blocksC nothing m ws δ i p q +_) (open-truth j xs)

  open-fit : (j : Nat) (xs : List (Piece A)) → Fit xs → Fit (open-at m ws j xs)
  open-fit j       []                      h                     = tt
  open-fit j       (counted k ∷ xs)        (_ , t)               = tt , open-fit j xs t
  open-fit zero    (closed w δ i p q ∷ xs) ((_ , _ , _ , a , b) , t) = fit-++ (opened m ws δ i p q) xs (fit-++ (pieces m ws 0 _ p) _ (fit-first 0 _ p a) (fit-first 0 _ q b)) t
  open-fit (suc j) (closed w δ i p q ∷ xs) (h , t)               = h , open-fit j xs t

------------------------------------------------------------------------
-- 5. Any number of units, in any order

  after : Order → Nat → List (Piece A) → List (Piece A)
  after o k xs = fst (looked m ws o k xs)

  looks-inside : (o : Order) (k : Nat) (xs : List (Piece A)) → Fit xs → Inside (total (after o k xs)) (total xs)
  looks-inside o zero    xs h = inside-refl (total xs)
  looks-inside o (suc k) xs h = go (widths xs)
    where
    go : (vs : List Nat) → Inside (total (fst (lookedC m ws o k vs xs))) (total xs)
    go []       = inside-refl (total xs)
    go (v ∷ vs) = inside-trans (total (after o k ys)) (total ys) (total xs) (looks-inside o k ys (open-fit j xs h)) (open-inside j xs h)
      where
      j = there (o (v ∷ vs)) (v ∷ vs)
      ys = open-at m ws j xs

  looks-fit : (o : Order) (k : Nat) (xs : List (Piece A)) → Fit xs → Fit (after o k xs)
  looks-fit o zero    xs h = h
  looks-fit o (suc k) xs h = go (widths xs)
    where
    go : (vs : List Nat) → Fit (fst (lookedC m ws o k vs xs))
    go []       = h
    go (v ∷ vs) = looks-fit o k _ (open-fit (there (o (v ∷ vs)) (v ∷ vs)) xs h)

  looks-truth : (o : Order) (k : Nat) (xs : List (Piece A)) → truth m ws (after o k xs) ≡ truth m ws xs
  looks-truth o zero    xs = refl
  looks-truth o (suc k) xs = go (widths xs)
    where
    go : (vs : List Nat) → truth m ws (fst (lookedC m ws o k vs xs)) ≡ truth m ws xs
    go []       = refl
    go (v ∷ vs) = trans (looks-truth o k _) (open-truth (there (o (v ∷ vs)) (v ∷ vs)) xs)

  -- The first k units are the same, however many follow.
  looks-on : (o : Order) (k g : Nat) (xs : List (Piece A)) → after o (k + g) xs ≡ after o g (after o k xs)
  looks-on o zero    g xs = refl
  looks-on o (suc k) g xs = go (widths xs) refl
    where
    idle : (g : Nat) → [] ≡ widths xs → xs ≡ after o g xs
    idle zero    e = refl
    idle (suc g) e = subst (λ vs → xs ≡ fst (lookedC m ws o g vs xs)) e refl
    go : (vs : List Nat) → vs ≡ widths xs → fst (lookedC m ws o (k + g) vs xs) ≡ after o g (fst (lookedC m ws o k vs xs))
    go []       e = idle g e
    go (v ∷ vs) e = looks-on o k g _

------------------------------------------------------------------------
-- 6. The work: one split for each unit that is used, and one more piece

  size-first : (δ : Decisions) (p : Plan A) → size (pieces m ws 0 δ p) ≡ 1
  size-first δ (block n ks gs g) = refl
  size-first δ (split i p q)     = go (decided i δ)
    where
    go : (d : Maybe Bool) → size (piecesC m ws d 0 δ i p q) ≡ 1
    go (just false) = size-first δ p
    go (just true)  = size-first δ q
    go nothing      = refl

  private
    size-opened : (δ : Decisions) (i : ID) (p q : Plan A) → size (opened m ws δ i p q) ≡ 2
    size-opened δ i p q = trans (size-++ (pieces m ws 0 _ p) (pieces m ws 0 _ q)) (plus (size-first _ p) (size-first _ q))

  private
    chosen : (j v : Nat) (vs : List Nat) → is-there (there j (v ∷ vs)) (v ∷ vs) ≡ true
    chosen j v vs = go (is-there j (v ∷ vs)) refl
      where
      go : (b : Bool) → is-there j (v ∷ vs) ≡ b → is-there (or-first b j) (v ∷ vs) ≡ true
      go true  e = e
      go false e = refl

    still-++ : (xs ys : List (Piece A)) → still-to-open (xs ++ ys) ≡ still-to-open xs + still-to-open ys
    still-++ []                      ys = refl
    still-++ (counted _ ∷ xs)        ys = still-++ xs ys
    still-++ (closed _ δ i p q ∷ xs) ys = trans (cong (to-openC nothing δ i p q +_) (still-++ xs ys)) (sym (+-assoc (to-openC nothing δ i p q) _ _))

  still-first : (δ : Decisions) (p : Plan A) → still-to-open (pieces m ws 0 δ p) ≡ to-open δ p
  still-first δ (block n ks gs g) = refl
  still-first δ (split i p q)     = go (decided i δ)
    where
    go : (d : Maybe Bool) → still-to-open (piecesC m ws d 0 δ i p q) ≡ to-openC d δ i p q
    go (just false) = still-first δ p
    go (just true)  = still-first δ q
    go nothing      = +-zero _

  still-less : (f : Nat) (δ : Decisions) (p : Plan A) → still-to-open (pieces m ws f δ p) ≤ to-open δ p
  still-less f δ (block n ks gs g) = tt
  still-less f δ (split i p q)     = go (decided i δ) f
    where
    go : (d : Maybe Bool) (f : Nat) → still-to-open (piecesC m ws d f δ i p q) ≤ to-openC d δ i p q
    go (just false) f       = still-less f δ p
    go (just true)  f       = still-less f δ q
    go nothing      zero    = ≤-same (+-zero (to-openC nothing δ i p q))
    go nothing      (suc f) = ≤-trans L n (suc n) (subst (_≤ n) (sym (still-++ (pieces m ws f _ p) (pieces m ws f _ q))) (≤-plus Lp P Lq Q (still-less f _ p) (still-less f _ q))) (up n)
      where
      P = to-open ((i , false) ∷ δ) p
      Q = to-open ((i , true) ∷ δ) q
      n = P + Q
      Lp = still-to-open (pieces m ws f ((i , false) ∷ δ) p)
      Lq = still-to-open (pieces m ws f ((i , true) ∷ δ) q)
      L = still-to-open (pieces m ws f ((i , false) ∷ δ) p ++ pieces m ws f ((i , true) ∷ δ) q)
      up : (a : Nat) → a ≤ suc a
      up zero    = tt
      up (suc a) = up a

  -- One unit opens one split. It leaves one split fewer to open, and one piece more.
  open-one : (j : Nat) (xs : List (Piece A)) → is-there j (widths xs) ≡ true
           → (still-to-open xs ≡ suc (still-to-open (open-at m ws j xs))) × (size (open-at m ws j xs) ≡ suc (size xs))
  open-one j       []                      ()
  open-one j       (counted k ∷ xs)        e = fst (open-one j xs e) , cong suc (snd (open-one j xs e))
  open-one zero    (closed w δ i p q ∷ xs) e = cong suc (trans (plus (sym (trans (still-++ (pieces m ws 0 _ p) (pieces m ws 0 _ q)) (plus (still-first _ p) (still-first _ q)))) refl) (sym (still-++ (opened m ws δ i p q) xs)))
                                             , trans (size-++ (opened m ws δ i p q) xs) (plus (size-opened δ i p q) refl)
  open-one (suc j) (closed w δ i p q ∷ xs) e = trans (cong (to-openC nothing δ i p q +_) (fst (open-one j xs e))) (+-suc (to-openC nothing δ i p q) _) , cong suc (snd (open-one j xs e))

  -- Each unit makes one more piece, or is still there at the end.
  units : (o : Order) (k : Nat) (xs : List (Piece A)) → size (after o k xs) + snd (looked m ws o k xs) ≡ size xs + k
  units o zero    xs = refl
  units o (suc k) xs = go (widths xs) refl
    where
    go : (vs : List Nat) → widths xs ≡ vs → size (fst (lookedC m ws o k vs xs)) + snd (lookedC m ws o k vs xs) ≡ size xs + suc k
    go []       e = refl
    go (v ∷ vs) e = trans (units o k (open-at m ws j xs)) (trans (plus (snd (open-one j xs (trans (cong (is-there j) e) (chosen (o (v ∷ vs)) v vs)))) refl) (sym (+-suc (size xs) k)))
      where j = there (o (v ∷ vs)) (v ∷ vs)

  -- A piece is a counted block or a closed split.
  each-piece : (xs : List (Piece A)) → solves xs + size (widths xs) ≡ size xs
  each-piece []                      = refl
  each-piece (counted _ ∷ xs)        = cong suc (each-piece xs)
  each-piece (closed _ _ _ _ _ ∷ xs) = trans (+-suc (solves xs) _) (cong suc (each-piece xs))

  solves-first : (f : Nat) (δ : Decisions) (p : Plan A) → solves (pieces m ws f δ p) ≡ starts f δ p
  solves-first f δ (block n ks gs g) = refl
  solves-first f δ (split i p q)     = go (decided i δ) f
    where
    solves-++ : (xs ys : List (Piece _)) → solves (xs ++ ys) ≡ solves xs + solves ys
    solves-++ []                      ys = refl
    solves-++ (counted _ ∷ xs)        ys = cong suc (solves-++ xs ys)
    solves-++ (closed _ _ _ _ _ ∷ xs) ys = solves-++ xs ys
    go : (d : Maybe Bool) (f : Nat) → solves (piecesC m ws d f δ i p q) ≡ startsC d f δ i p q
    go (just false) f       = solves-first f δ p
    go (just true)  f       = solves-first f δ q
    go nothing      zero    = refl
    go nothing      (suc f) = trans (solves-++ (pieces m ws f _ p) _) (plus (solves-first f _ p) (solves-first f _ q))

------------------------------------------------------------------------
-- 7. Enough units open everything, and then the two numbers are the final one.

  private
    none-left : (xs : List (Piece A)) → still-to-open xs ≤ 0 → widths xs ≡ []
    none-left []                      h  = refl
    none-left (counted _ ∷ xs)        h  = none-left xs h
    none-left (closed _ _ _ _ _ ∷ xs) ()

  looks-all : (o : Order) (k : Nat) (xs : List (Piece A)) → still-to-open xs ≤ k → widths (after o k xs) ≡ []
  looks-all o zero    xs h = none-left xs h
  looks-all o (suc k) xs h = go (widths xs) refl
    where
    go : (vs : List Nat) → widths xs ≡ vs → widths (fst (lookedC m ws o k vs xs)) ≡ []
    go []       e = e
    go (v ∷ vs) e = looks-all o k (open-at m ws j xs) (subst (_≤ suc k) (fst (open-one j xs (trans (cong (is-there j) e) (chosen (o (v ∷ vs)) v vs)))) h)
      where j = there (o (v ∷ vs)) (v ∷ vs)

  all-open : (xs : List (Piece A)) → widths xs ≡ [] → total xs ≡ exactly (truth m ws xs)
  all-open []                      e  = refl
  all-open (counted k ∷ xs)        e  = cong (exactly k ⊕_) (all-open xs e)
  all-open (closed _ _ _ _ _ ∷ xs) ()

------------------------------------------------------------------------
-- 8. What a caller has

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) where

  -- Without a unit for looking
  no-unit : (o : Order) (f : Nat) → interval m ws o 0 f δ p ≡ without m ws f δ p
  no-unit o f = at-first m ws f δ p

  -- The status is the search's, for any number of units.
  same-status : (o : Order) (k f : Nat) → state (reported m ws o k f δ p) ≡ status (search f δ (tree p))
  same-status o k f = search-state m ws f δ p

  -- Starts of the solver, closed splits and unused units
  account-of : (o : Order) (k f : Nat) → (solves (inspected m ws o k f δ p) + size (widths (inspected m ws o k f δ p))) + snd (looked m ws o k (pieces m ws f δ p))
             ≡ (starts f δ p + size (widths (pieces m ws f δ p))) + k
  account-of o k f = trans (plus (each-piece m ws (inspected m ws o k f δ p)) refl) (trans (units m ws o k (pieces m ws f δ p))
    (plus (trans (sym (each-piece m ws (pieces m ws f δ p))) (plus (solves-first m ws f δ p) refl)) refl))

  module _ (asks : Asks-only m ws δ p) where

    private
      c = covers m ws δ p asks

      true-now : (o : Order) (k f : Nat) → truth m ws (inspected m ws o k f δ p) ≡ final m ws δ p
      true-now o k f = trans (looks-truth m ws o k (pieces m ws f δ p)) (trans (truth-first m ws f δ p) (sym (by-blocks-final m ws δ p asks)))

    -- g more units in the same order never widen the bounds.
    refines : (o : Order) (k g f : Nat) → Inside (interval m ws o (k + g) f δ p) (interval m ws o k f δ p)
    refines o k g f = subst (λ xs → Inside (total xs) (interval m ws o k f δ p)) (sym (looks-on m ws o k g (pieces m ws f δ p)))
      (looks-inside m ws o g (inspected m ws o k f δ p) (looks-fit m ws o k _ (fit-first m ws f δ p c)))

    -- In any order they lie inside CA25D's.
    sharper : (o : Order) (k f : Nat) → Inside (interval m ws o k f δ p) (without m ws f δ p)
    sharper o k f = subst (Inside (interval m ws o k f δ p)) (no-unit o f) (looks-inside m ws o k _ (fit-first m ws f δ p c))

    -- As many units as there are splits that some row reaches
    enough : (o : Order) (k f : Nat) → to-open δ p ≤ k → interval m ws o k f δ p ≡ exactly (final m ws δ p)
    enough o k f h = trans (all-open m ws (inspected m ws o k f δ p) (looks-all m ws o k _ (≤-trans (still-to-open (pieces m ws f δ p)) (to-open δ p) k (still-less m ws f δ p) h))) (cong exactly (true-now o k f))

    sound : (o : Order) (k f : Nat) → Inside (exactly (final m ws δ p)) (interval m ws o k f δ p)
    sound o k f = subst (λ b → Inside b (interval m ws o k f δ p)) (enough o (k + N) f (subst (N ≤_) (+-comm N k) (≤-more N k))) (refines o k N f)
      where N = to-open δ p
