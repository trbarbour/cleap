{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22G, the theorems. Selection is indexing into the list of successful completions,
-- at every number and for any request. Under coverage this list is CA20C's path order
-- without the rows that fail or are halted, and selection and rank are inverse.
module CA22G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Bag using (to ; from ; from-to ; each ; Dec ; yes ; no ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; sameID ; decided ; search ; answers)
open import CA14C.Program using (Keys ; Bits ; Var ; look ; rows ; map ; select)
open import CA14C.Paths using (select-in)
open import CA14C.Project using (size)
open import CA15C.Finite using () renaming (Once to No-repeats)
open import CA18D.Word using (Consistent ; length ; need ; key-at ; consistent ; known ; shut ; open-listed ; sameID-self)
open import CA18D.Paths using (fitting-once ; consistent≅)
open import CA18D.Keyed using (assign ; values ; bit-of ; spread ; by-key)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow ; completions ; unguarded)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends ; results ; searched)
open import CA20C.Assign using (assigned ; assigned-named ; more ; drawn-bit ; bit-there)
open import CA20C.Partition using (Covers)
open import CA20C.Order using (assignments ; by-path ; by-path-once ; permutation ; labelled ; own-kind)
open import CA22G.Success

private variable
  A B C : Set

------------------------------------------------------------------------
-- Numbers and lists

-- Zero-based indexing, the specification
infix 6 _!_
_!_ : List A → Nat → Maybe A
[]       ! k     = nothing
(x ∷ xs) ! zero  = just x
(x ∷ xs) ! suc k = xs ! k

mapped : (A → B) → Maybe A → Maybe B
mapped g (just x) = just (g x)
mapped g nothing  = nothing

private
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  over : (b k : Nat) → (k < b) ≡ false → b + (k - b) ≡ k
  over zero    k       e = refl
  over (suc b) (suc k) e = cong suc (over b k e)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-same : (xs : List A) → map (λ x → x) xs ≡ xs
  map-same []       = refl
  map-same (x ∷ xs) = cong (x ∷_) (map-same xs)

  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  !-map : (g : A → B) (xs : List A) (k : Nat) → map g xs ! k ≡ mapped g (xs ! k)
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  !-left : (xs ys : List A) (k : Nat) → (k < size xs) ≡ true → (xs ++ ys) ! k ≡ xs ! k
  !-left (x ∷ xs) ys zero    e = refl
  !-left (x ∷ xs) ys (suc k) e = !-left xs ys k e

  !-right : (xs ys : List A) (k : Nat) → (xs ++ ys) ! (size xs + k) ≡ ys ! k
  !-right []       ys k = refl
  !-right (x ∷ xs) ys k = !-right xs ys k

  !-in : (xs : List A) (k : Nat) {x : A} → xs ! k ≡ just x → (k < size xs) ≡ true
  !-in (_ ∷ xs) zero    e = refl
  !-in (_ ∷ xs) (suc k) e = !-in xs k e

  -- Past a block of known size, and before its end
  past : (xs ys : List A) (s k : Nat) → size xs ≡ s → (k < s) ≡ false → (xs ++ ys) ! k ≡ ys ! (k - s)
  past xs ys s k refl e = trans (cong ((xs ++ ys) !_) (sym (over s k e))) (!-right xs ys (k - s))

  within : (xs ys : List A) (s k : Nat) → size xs ≡ s → (k < s) ≡ true → (xs ++ ys) ! k ≡ xs ! k
  within xs ys s k refl e = !-left xs ys k e

  below-add : (a b k : Nat) → ((a + k) < (a + b)) ≡ (k < b)
  below-add zero    b k = refl
  below-add (suc a) b k = below-add a b k

  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

  hit : (xs : List A) (k : Nat) {x : A} → xs ! k ≡ just x → x ∈ xs
  hit (y ∷ xs) zero    {x} e = inl (cong (the x) e)
  hit (y ∷ xs) (suc k) e = inr (hit xs k e)

  place-of : (xs : List A) {x : A} → x ∈ xs → Σ Nat λ k → xs ! k ≡ just x
  place-of (_ ∷ xs) (inl e) = 0 , cong just e
  place-of (_ ∷ xs) (inr i) = let k , e = place-of xs i in suc k , e

  position : (xs : List A) {x : A} → x ∈ xs → Nat
  position (_ ∷ xs) (inl _) = 0
  position (_ ∷ xs) (inr i) = suc (position xs i)

  position-hit : (xs : List A) (k : Nat) {x : A} (e : xs ! k ≡ just x) → position xs (hit xs k e) ≡ k
  position-hit (y ∷ xs) zero    e = refl
  position-hit (y ∷ xs) (suc k) e = cong suc (position-hit xs k e)

  one-place : (xs : List A) → No-repeats xs → (j k : Nat) {x : A} → xs ! j ≡ just x → xs ! k ≡ just x → j ≡ k
  one-place xs o j k p q = trans (sym (position-hit xs j p)) (trans (cong (position xs) (o _ (hit xs j p) (hit xs k q))) (position-hit xs k q))

  select-once : (p : A → Bool) (xs : List A) → No-repeats xs → No-repeats (select p xs)
  select-once p xs o y q r = trans (sym (from-to s q)) (trans (cong (from s) (both (o y _ _) (bit-once _ _))) (from-to s r))
    where
    s = select-in p xs y
    both : {P Q : Set} {a a′ : P} {b b′ : Q} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
    both refl refl = refl
    bit-once : {b : Bool} (e e′ : b ≡ true) → e ≡ e′
    bit-once {b} = unique (λ { false false → yes refl ; false true → no (λ ()) ; true false → no (λ ()) ; true true → yes refl })

------------------------------------------------------------------------
-- 1. The bits of a number

rows-size : (n : Nat) → size (rows n) ≡ top (ladder n)
rows-size zero    = refl
rows-size (suc n) = trans (size-++ (map (false ,_) (rows n)) _) (trans (sum (trans (size-map _ (rows n)) (rows-size n)) (trans (size-map _ (rows n)) (rows-size n))) (sym (double (top (ladder n)))))
  where
  sum : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sum refl refl = refl
  double : (s : Nat) → s * 2 ≡ s + s
  double zero    = refl
  double (suc s) = cong suc (trans (cong suc (double s)) (sym (+-suc s s)))

bits-found : (n k : Nat) → (k < top (ladder n)) ≡ true → rows n ! k ≡ just (bits n (ladder n) k)
bits-found zero    zero e = refl
bits-found (suc n) k    e = by (or-else (k < s))
  where
  s = top (ladder n)
  F = map (false ,_) (rows n)
  sF : size F ≡ s
  sF = trans (size-map _ (rows n)) (rows-size n)
  T-in : (k < s) ≡ false → ((k - s) < s) ≡ true
  T-in h = trans (sym (below-add s s (k - s))) (trans (cong (_< (s + s)) (over s k h)) (trans (cong (k <_) (sym (trans (sym (rows-size (suc n))) (trans (size-++ F _) (trans (cong (_+ size (map (true ,_) (rows n))) sF) (cong (s +_) (trans (size-map _ (rows n)) (rows-size n)))))))) e))
  by : ((k < s) ≡ true) ⊎ ((k < s) ≡ false) → rows (suc n) ! k ≡ just (digit (k < s) n (ladder n) k)
  by (inl h) = trans (within F _ s k sF h) (trans (!-map _ (rows n) k) (trans (cong (mapped _) (bits-found n k h)) (cong (λ b → just (digit b n (ladder n) k)) (sym h))))
  by (inr h) = trans (past F _ s k sF h) (trans (!-map _ (rows n) (k - s)) (trans (cong (mapped _) (bits-found n (k - s) (T-in h))) (cong (λ b → just (digit b n (ladder n) k)) (sym h))))

number-found : (n : Nat) (σ : Bits n) → rows n ! number n (ladder n) σ ≡ just σ
number-found zero    _           = refl
number-found (suc n) (false , σ) = let e = trans (!-map (false ,_) (rows n) (number n (ladder n) σ)) (cong (mapped _) (number-found n σ)) in
  trans (!-left (map (false ,_) (rows n)) (map (true ,_) (rows n)) (number n (ladder n) σ) (!-in (map (false ,_) (rows n)) (number n (ladder n) σ) e)) e
number-found (suc n) (true , σ)  = trans (cong (λ s → rows (suc n) ! (s + number n (ladder n) σ)) (sym (trans (size-map (false ,_) (rows n)) (rows-size n))))
  (trans (!-right (map (false ,_) (rows n)) (map (true ,_) (rows n)) (number n (ladder n) σ)) (trans (!-map (true ,_) (rows n) (number n (ladder n) σ)) (cong (mapped _) (number-found n σ))))

------------------------------------------------------------------------
-- 2. The completions of one path

spread-out : (m : Nat) (ws : Keys m) (δ : Decisions) (r : Route) → completions m ws δ r ≡ map (spread m (follow δ r) ws) (rows (need m (follow δ r) ws))
spread-out m ws δ r = trans (unguarded m (follow δ r) ws) (sym (by-key m (follow δ r) ws))

-- The weight of a path: a power of two, by the open requested keys
weight : (m : Nat) → Keys m → Decisions → Route → Nat
weight m ws δ r = top (ladder (need m (follow δ r) ws))

weight-size : (m : Nat) (ws : Keys m) (δ : Decisions) (r : Route) → size (completions m ws δ r) ≡ weight m ws δ r
weight-size m ws δ r = trans (cong size (spread-out m ws δ r)) (trans (size-map _ (rows (need m (follow δ r) ws))) (rows-size (need m (follow δ r) ws)))

row-found : (m : Nat) (ws : Keys m) (δ : Decisions) (r : Route) (k : Nat) → (k < weight m ws δ r) ≡ true
          → completions m ws δ r ! k ≡ just (row-at m ws (follow δ r) (open-at m ws (follow δ r)) (ladder (need m (follow δ r) ws)) k)
row-found m ws δ r k e = trans (cong (_! k) (spread-out m ws δ r)) (trans (!-map _ (rows n) k) (cong (mapped _) (bits-found n k e)))
  where n = need m (follow δ r) ws

-- The open keys' bits, read off a consistent row, give the row back.
private
  read-back : (α : ID → Bool) (os : List ID) (i : ID) → i ∈ os → decided i (assign os (read α os)) ≡ just (α i)
  read-back α (j ∷ os) i m with sameID i j in q
  ... | true  = cong (λ k → just (α k)) (sym (CA18D.Word.sameID-sound i j q))
  read-back α (j ∷ os) i (inr m) | false = read-back α os i m
  read-back α (j ∷ os) i (inl e) | false with trans (sym q) (trans (cong (sameID i) e) (sameID-self i))
  ... | ()

  earlier : (i : ID) (δ ε : Decisions) (b : Bool) → decided i δ ≡ just b → decided i (δ ++ ε) ≡ just b
  earlier i ((j , c) ∷ δ) ε b e with sameID i j
  ... | true  = e
  ... | false = earlier i δ ε b e

  later : (i : ID) (δ ε : Decisions) → decided i δ ≡ nothing → decided i (δ ++ ε) ≡ decided i ε
  later i []            ε e = refl
  later i ((j , c) ∷ δ) ε e with sameID i j
  later i ((j , c) ∷ δ) ε () | true
  ... | false = later i δ ε e

  by-position : (m : Nat) (η : Decisions) (ws : Keys m) (ρ : Bits m) → ((x : Var m) → bit-of (decided (key-at m ws x) η) ≡ look m ρ x) → values m η ws ≡ ρ
  by-position zero    η _        _       h = refl
  by-position (suc m) η (i , is) (b , ρ) h = pair (h (inl tt)) (by-position m η is ρ λ x → h (inr x))
    where
    pair : {b b′ : Bool} {ρ ρ′ : Bits m} → b ≡ b′ → ρ ≡ ρ′ → (b , ρ) ≡ (b′ , ρ′)
    pair refl refl = refl

row-back : (m : Nat) (ws : Keys m) (ε : Decisions) (ρ : Bits m) → Consistent m ε ws ρ → spread m ε ws (read (assigned m ws [] ρ) (open-at m ws ε)) ≡ ρ
row-back m ws ε ρ c = by-position m _ ws ρ each-bit
  where
  α = assigned m ws [] ρ
  os = open-at m ws ε
  each-bit : (x : Var m) → bit-of (decided (key-at m ws x) (ε ++ assign os (read α os))) ≡ look m ρ x
  each-bit x = go (decided i ε) refl
    where
    i = key-at m ws x
    -- All positions of a key have one bit.
    own : α i ≡ look m ρ x
    own = let n , e = assigned-named m ws [] ρ i (x , refl) in trans e (drawn-bit m ε ws ρ i (look m ρ x) (more m ε ws ρ i (look m ρ x) (x , refl) refl c) n)
    go : (d : Maybe Bool) → decided i ε ≡ d → bit-of (decided i (ε ++ assign os (read α os))) ≡ look m ρ x
    go (just b) u = trans (cong bit-of (earlier i ε _ b u)) (sym (bit-there m ε ws ρ i b u c x refl))
    go nothing  u = trans (cong bit-of (trans (later i ε _ u) (read-back α os i (open-listed m (shut ε) ws x (cong known u))))) own

row-numbered : (m : Nat) (ws : Keys m) (δ : Decisions) (r : Route) (ρ : Bits m) → Consistent m (follow δ r) ws ρ
             → completions m ws δ r ! row-number m ws (open-at m ws (follow δ r)) (ladder (need m (follow δ r) ws)) ρ ≡ just ρ
row-numbered m ws δ r ρ c = trans (cong (_! k) (spread-out m ws δ r)) (trans (!-map _ (rows n) k) (trans (cong (mapped _) (number-found n σ)) (cong just (row-back m ws ε ρ c))))
  where
  ε = follow δ r
  n = need m ε ws
  σ = read (assigned m ws [] ρ) (open-at m ws ε)
  k = number n (ladder n) σ

------------------------------------------------------------------------
-- 3. The list of successes, for any request

successes : (m : Nat) → Keys m → Decisions → Nat → List (End A) → List (Success m A)
successes m ws δ n []                  = []
successes m ws δ n ((r , won v) ∷ es)  = map (_, (r , n , v)) (completions m ws δ r) ++ successes m ws δ (suc n) es
successes m ws δ n ((r , lost) ∷ es)   = successes m ws δ n es
successes m ws δ n ((r , halted) ∷ es) = successes m ws δ n es

-- Selection is indexing, for every number.
pick-list : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (es : List (End A)) (k : Nat) → pick m ws δ n es k ≡ successes m ws δ n es ! k
pick-list m ws δ n []                  k = refl
pick-list m ws δ n ((r , lost) ∷ es)   k = pick-list m ws δ n es k
pick-list m ws δ n ((r , halted) ∷ es) k = pick-list m ws δ n es k
pick-list {A} m ws δ n ((r , won v) ∷ es) k = by (or-else (k < s))
  where
  s = weight m ws δ r
  with-path : Bits m → Success m A
  with-path ρ = ρ , r , n , v
  X = map with-path (completions m ws δ r)
  Y = successes m ws δ (suc n) es
  sX : size X ≡ s
  sX = trans (size-map _ (completions m ws δ r)) (weight-size m ws δ r)
  chosen : Bool → Maybe (Success m A)
  chosen b = choose b m ws δ n r v es (open-at m ws (follow δ r)) (ladder (need m (follow δ r) ws)) k
  by : ((k < s) ≡ true) ⊎ ((k < s) ≡ false) → chosen (k < s) ≡ (X ++ Y) ! k
  by (inl h) = trans (cong chosen h) (sym (trans (within X Y s k sX h) (trans (!-map with-path (completions m ws δ r) k) (cong (mapped with-path) (row-found m ws δ r k h)))))
  by (inr h) = trans (cong chosen h) (trans (pick-list m ws δ (suc n) es (k - s)) (sym (past X Y s k sX h)))

-- The rank of a row is a number at which it is selected.
seek-list : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (es : List (End A)) (ρ : Bits m) (k : Nat) → seek m ws δ es ρ ≡ just k → mapped fst (successes m ws δ n es ! k) ≡ just ρ
seek-list m ws δ n ((r , lost) ∷ es)   ρ k e = seek-list m ws δ n es ρ k e
seek-list m ws δ n ((r , halted) ∷ es) ρ k e = seek-list m ws δ n es ρ k e
seek-list {A} m ws δ n ((r , won v) ∷ es) ρ k e = by (or-else (consistent m (follow δ r) ws ρ))
  where
  s = weight m ws δ r
  with-path : Bits m → Success m A
  with-path ρ = ρ , r , n , v
  X = map with-path (completions m ws δ r)
  Y = successes m ws δ (suc n) es
  sX : size X ≡ s
  sX = trans (size-map _ (completions m ws δ r)) (weight-size m ws δ r)
  j = row-number m ws (open-at m ws (follow δ r)) (ladder (need m (follow δ r) ws)) ρ
  sought : Bool → Maybe Nat
  sought b = seek-in b m ws δ es (open-at m ws (follow δ r)) ρ
  further : (o : Maybe Nat) → seek m ws δ es ρ ≡ o → more-by s o ≡ just k → mapped fst ((X ++ Y) ! k) ≡ just ρ
  further (just l) q u = trans (cong (λ k → mapped fst ((X ++ Y) ! k)) (trans (sym (cong (the 0) u)) (cong (_+ l) (sym sX)))) (trans (cong (mapped fst) (!-right X Y l)) (seek-list m ws δ (suc n) es ρ l q))
  by : (consistent m (follow δ r) ws ρ ≡ true) ⊎ (consistent m (follow δ r) ws ρ ≡ false) → mapped fst ((X ++ Y) ! k) ≡ just ρ
  by (inl h) = trans (cong (λ k → mapped fst ((X ++ Y) ! k)) (sym (cong (the 0) (trans (cong sought (sym h)) e))))
    (cong (mapped fst) (trans (!-left X Y j (!-in X j here)) here))
    where
    here : X ! j ≡ just (with-path ρ)
    here = trans (!-map with-path (completions m ws δ r) j) (cong (mapped with-path) (row-numbered m ws δ r ρ (to (consistent≅ m (follow δ r) ws ρ) h)))
  by (inr h) = further (seek m ws δ es ρ) refl (trans (cong sought (sym h)) e)

-- Each row of the list has a rank.
seek-finds : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (es : List (End A)) (ρ : Bits m) → ρ ∈ map fst (successes m ws δ n es) → Σ Nat λ k → seek m ws δ es ρ ≡ just k
seek-finds m ws δ n ((r , lost) ∷ es)   ρ i = seek-finds m ws δ n es ρ i
seek-finds m ws δ n ((r , halted) ∷ es) ρ i = seek-finds m ws δ n es ρ i
seek-finds {A} m ws δ n ((r , won v) ∷ es) ρ i = by (consistent m (follow δ r) ws ρ) refl
  where
  R = completions m ws δ r
  here-or-later : (ρ ∈ R) ⊎ (ρ ∈ map fst (successes m ws δ (suc n) es))
  here-or-later = ∈-++⁻ R (subst (ρ ∈_) (trans (map-++ fst (map (_, (r , n , v)) R) _) (two (trans (map-map fst _ R) (map-same R)) refl)) i)
  by : (b : Bool) → consistent m (follow δ r) ws ρ ≡ b → Σ Nat λ k → seek-in b m ws δ es (open-at m ws (follow δ r)) ρ ≡ just k
  by true  h = _ , refl
  by false h = go here-or-later
    where
    go : (ρ ∈ R) ⊎ (ρ ∈ map fst (successes m ws δ (suc n) es)) → Σ Nat λ k → more-by (weight m ws δ r) (seek m ws δ es ρ) ≡ just k
    go (inr j) = let k , e = seek-finds m ws δ (suc n) es ρ j in weight m ws δ r + k , cong (more-by (weight m ws δ r)) e
    go (inl j) with trans (sym h) (from (consistent≅ m (follow δ r) ws ρ) (to (fitting-once m (follow δ r) ws ρ) (subst (ρ ∈_) (unguarded m (follow δ r) ws) j)))
    ... | ()

-- The number of the answer is its place among the runtime's answers.
private
  in-answers : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (es : List (End A)) (ρ : Bits m) (r : Route) (j : Nat) (v : A)
             → (ρ , r , j , v) ∈ successes m ws δ n es → (Σ Nat λ i → (j ≡ n + i) × (results es ! i ≡ just v)) × (((r , won v) ∈ es) × Consistent m (follow δ r) ws ρ)
  in-answers m ws δ n ((q , lost) ∷ es)   ρ r j v i = let a , b , c = in-answers m ws δ n es ρ r j v i in a , inr b , c
  in-answers m ws δ n ((q , halted) ∷ es) ρ r j v i = let a , b , c = in-answers m ws δ n es ρ r j v i in a , inr b , c
  in-answers {A} m ws δ n ((q , won w) ∷ es) ρ r j v i = by (∈-++⁻ (map (_, (q , n , w)) (completions m ws δ q)) i)
    where
    by : ((ρ , r , j , v) ∈ map (_, (q , n , w)) (completions m ws δ q)) ⊎ ((ρ , r , j , v) ∈ successes m ws δ (suc n) es) → _
    by (inr i) = let (a , e , g) , b , c = in-answers m ws δ (suc n) es ρ r j v i in (suc a , trans e (sym (+-suc n a)) , g) , inr b , c
    by (inl i) = let σ , l , e = to (CA14C.Paths.map-in (_, (q , n , w)) (completions m ws δ q) (ρ , r , j , v)) i in
      (0 , trans (sym (cong (λ s → fst (snd (snd s))) e)) (sym (plus-zero n)) , cong (λ s → just (snd (snd (snd s)))) e)
      , inl (cong (λ s → fst (snd s) , won (snd (snd (snd s)))) e)
      , subst (λ s → Consistent m (follow δ (fst (snd s))) ws (fst s)) e (to (fitting-once m (follow δ q) ws σ) (subst (σ ∈_) (unguarded m (follow δ q) ws) l))
      where
      plus-zero : (n : Nat) → n + 0 ≡ n
      plus-zero zero    = refl
      plus-zero (suc n) = cong suc (plus-zero n)

wins : Kind A → Bool
wins (won _) = true
wins lost    = false
wins halted  = false

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  private
    S = successes m ws δ 0 (ends f δ t)

  select-list : (k : Nat) → selected m ws f δ t k ≡ S ! k
  select-list = pick-list m ws δ 0 (ends f δ t)

  -- The occurrence: the answer's number in the runtime's own list, and its path
  occurrence : (k : Nat) (ρ : Bits m) (r : Route) (j : Nat) (v : A) → selected m ws f δ t k ≡ just (ρ , r , j , v)
             → (answers (search f δ t) ! j ≡ just v) × (((r , won v) ∈ ends f δ t) × Consistent m (follow δ r) ws ρ)
  occurrence k ρ r j v e = let (i , p , q) , b , c = in-answers m ws δ 0 (ends f δ t) ρ r j v (hit S k (trans (sym (select-list k)) e)) in
    trans (cong₂! p) (trans (cong (λ o → answers o ! i) (searched f δ t)) q) , b , c
    where
    cong₂! : {i : Nat} → j ≡ i → answers (search f δ t) ! j ≡ answers (search f δ t) ! i
    cong₂! = cong (answers (search f δ t) !_)

  rank-select : (ρ : Bits m) (k : Nat) → ranked m ws f δ t ρ ≡ just k → mapped fst (selected m ws f δ t k) ≡ just ρ
  rank-select ρ k e = trans (cong (mapped fst) (select-list k)) (seek-list m ws δ 0 (ends f δ t) ρ k e)

  selected-has-rank : (k : Nat) (ρ : Bits m) → mapped fst (selected m ws f δ t k) ≡ just ρ → Σ Nat λ j → ranked m ws f δ t ρ ≡ just j
  selected-has-rank k ρ e = seek-finds m ws δ 0 (ends f δ t) ρ (hit (map fst S) k (trans (!-map fst S k) (trans (sym (cong (mapped fst) (select-list k))) e)))

------------------------------------------------------------------------
-- 4. Under coverage: the successful subsequence of CA20C's path order

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    S = successes m ws δ 0 (ends f δ t)
    -- The row's own fate, which looks at no other path
    succeeds : Bits m → Bool
    succeeds ρ = wins (own-kind m ws δ t h f ρ)

  winning-rows : List (Bits m)
  winning-rows = select succeeds (by-path m ws δ (ends f δ t))

  subsequence : map fst S ≡ winning-rows
  subsequence = trans (kept 0 (ends f δ t)) (trans (cong (λ xs → map fst (select (λ x → wins (snd x)) xs)) (labelled m ws δ t h f)) (picked (by-path m ws δ (ends f δ t))))
    where
    K = own-kind m ws δ t h f
    select-++ : {B : Set} (p : B → Bool) (xs ys : List B) → select p (xs ++ ys) ≡ select p xs ++ select p ys
    select-++ p []       ys = refl
    select-++ p (x ∷ xs) ys with p x
    ... | true  = cong (x ∷_) (select-++ p xs ys)
    ... | false = select-++ p xs ys
    all : (v : A) (ρs : List (Bits m)) → select (λ x → wins (snd x)) (map (_, won v) ρs) ≡ map (_, won v) ρs
    all v []       = refl
    all v (ρ ∷ ρs) = cong ((ρ , won v) ∷_) (all v ρs)
    no-row : (k : Kind A) → wins k ≡ false → (ρs : List (Bits m)) → select (λ x → wins (snd x)) (map (_, k) ρs) ≡ []
    no-row k e []       = refl
    no-row k e (ρ ∷ ρs) rewrite e = no-row k e ρs
    label : End A → List (Bits m × Kind A)
    label e = map (_, snd e) (completions m ws δ (fst e))
    kept : (n : Nat) (es : List (End A)) → map fst (successes m ws δ n es) ≡ map fst (select (λ x → wins (snd x)) (each es label))
    kept n []                  = refl
    kept n ((r , won v) ∷ es)  = trans (map-++ fst (map (_, (r , n , v)) (completions m ws δ r)) _) (trans (two (trans (map-map fst _ (completions m ws δ r)) (sym (trans (cong (map fst) (all v (completions m ws δ r))) (map-map fst _ (completions m ws δ r))))) (kept (suc n) es))
      (sym (trans (cong (map fst) (select-++ _ (label (r , won v)) _)) (map-++ fst (select _ (label (r , won v))) _))))
    kept n ((r , lost) ∷ es)   = trans (kept n es) (sym (cong (map fst) (trans (select-++ _ (label (r , lost)) _) (two (no-row lost refl (completions m ws δ r)) refl))))
    kept n ((r , halted) ∷ es) = trans (kept n es) (sym (cong (map fst) (trans (select-++ _ (label (r , halted)) _) (two (no-row halted refl (completions m ws δ r)) refl))))
    picked : (ρs : List (Bits m)) → map fst (select (λ x → wins (snd x)) (map (λ ρ → ρ , K ρ) ρs)) ≡ select succeeds ρs
    picked []       = refl
    picked (ρ ∷ ρs) with wins (K ρ)
    ... | true  = cong (ρ ∷_) (picked ρs)
    ... | false = picked ρs

  select-row : (k : Nat) → mapped fst (selected m ws f δ t k) ≡ winning-rows ! k
  select-row k = trans (cong (mapped fst) (select-list m ws f δ t k)) (trans (sym (!-map fst S k)) (cong (_! k) subsequence))

  -- Numbers below the count are served, and only those.
  refused-past : (k : Nat) → (k < size winning-rows) ≡ false → selected m ws f δ t k ≡ nothing
  refused-past k e = none (selected m ws f δ t k) (trans (select-row k) (out winning-rows k e))
    where
    out : {B : Set} (xs : List B) (k : Nat) → (k < size xs) ≡ false → xs ! k ≡ nothing
    out []       k       e = refl
    out (_ ∷ xs) (suc k) e = out xs k e
    none : (o : Maybe (Success m A)) → mapped fst o ≡ nothing → o ≡ nothing
    none nothing e = refl

  served : (k : Nat) → (k < size winning-rows) ≡ true → Σ (Success m A) λ s → selected m ws f δ t k ≡ just s
  served k e = some (selected m ws f δ t k) (trans (select-row k) (snd (there winning-rows k e)))
    where
    there : {B : Set} (xs : List B) (k : Nat) → (k < size xs) ≡ true → Σ B λ x → xs ! k ≡ just x
    there (x ∷ xs) zero    e = x , refl
    there (_ ∷ xs) (suc k) e = there xs k e
    some : {ρ : Bits m} (o : Maybe (Success m A)) → mapped fst o ≡ just ρ → Σ (Success m A) λ s → o ≡ just s
    some (just s) e = s , refl

  -- A row has a rank exactly if it is consistent and succeeds.
  has-rank : (ρ : Bits m) → Consistent m δ ws ρ → succeeds ρ ≡ true → Σ Nat λ k → ranked m ws f δ t ρ ≡ just k
  has-rank ρ c e = seek-finds m ws δ 0 (ends f δ t) ρ (subst (ρ ∈_) (sym subsequence) (from (select-in succeeds _ ρ)
    (from (permutation m ws δ t h f ρ) (subst (ρ ∈_) (sym (unguarded m δ ws)) (from (fitting-once m δ ws ρ) c)) , e)))

  rank-succeeds : (ρ : Bits m) (k : Nat) → ranked m ws f δ t ρ ≡ just k → Consistent m δ ws ρ × (succeeds ρ ≡ true)
  rank-succeeds ρ k e = let i , s = to (select-in succeeds _ ρ) (hit winning-rows k (trans (sym (select-row k)) (rank-select m ws f δ t ρ k e))) in
    to (fitting-once m δ ws ρ) (subst (ρ ∈_) (unguarded m δ ws) (to (permutation m ws δ t h f ρ) i)) , s

  -- No row is there twice, so the number that comes back is the one that was asked for.
  select-rank : (k : Nat) (ρ : Bits m) → mapped fst (selected m ws f δ t k) ≡ just ρ → ranked m ws f δ t ρ ≡ just k
  select-rank k ρ e = let j , q = selected-has-rank m ws f δ t k ρ e in
    trans q (cong just (one-place winning-rows (select-once succeeds _ (by-path-once m ws δ t h f)) j k (trans (sym (select-row j)) (rank-select m ws f δ t ρ j q)) (trans (sym (select-row k)) e)))
