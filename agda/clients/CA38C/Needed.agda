{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: how many new answers does "this draw isn't v" need on the chain x, y, z? If any list of answers leaves the wanted rows, then one with at
-- most one answer to each draw does. Draws behind the one in question need none: so it is one for x, two for y and three for z.
module CA38C.Needed where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag hiding (one)
open import Kics.Runtime using (_≤_)
open import CA11H.Direct using (when)
open import CA31A.Stock using (Answer)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA35B.Depths using (not)
open import CA35B.Rows using (nums; sift; each≡)
open import CA35C.Asked
open import CA36C.Kept using (≤-self; ≤-trans)
open import CA37C.Depths using (By-depth; leaves; leaves≡; put)
open import CA37C.Decide using (AtMost)
open import CA37C.OneDraw using (left-is; is-put)
open import CA37C.Rows
open import CA38C.OneDraw
open import CA38C.Shapes
open import CA38C.Stage

------------------------------------------------------------------------
-- 1. Three loops

module _ (Y Z : Nat → Draw) (T : Row → Bool) where

  in-z : Nat → Nat → Nat → List Row
  in-z x y z = when (T (x , y , z)) ((x , y , z) ∷ [])

  in-y : Nat → Nat → List Row
  in-y x y = each (nums (Z y)) (in-z x y)

  in-x : Nat → List Row
  in-x x = each (nums (Y x)) (in-y x)

  loops-of : Draw → List Row
  loops-of X = each (nums X) in-x

yes-to-all : Row → Bool
yes-to-all _ = true

-- What answers leave, by depth
after : Answers → Which → Nat → Draw
after l w m = leaves (answer-to l w) m

rows-are : (l : Answers) (b : Nat) → rows l b ≡ loops-of (after l second) (after l third) yes-to-all (after l first b)
rows-are l b = trans (cong (λ d → each (nums d) λ x → each (numbers l second x) λ y → each (numbers l third y) λ z → (x , y , z) ∷ []) (left-is l first b))
  (each≡ (nums (after l first b)) λ x → trans (cong (λ d → each (nums d) λ y → each (numbers l third y) λ z → (x , y , z) ∷ []) (left-is l second x))
    (each≡ (nums (after l second x)) λ y → cong (λ d → each (nums d) λ z → (x , y , z) ∷ []) (left-is l third y)))

wanted-are : (l : Answers) (b : Nat) (w : Which) (v : Nat) → without l b w v ≡ loops-of (after l second) (after l third) (isn't w v) (after l first b)
wanted-are l b w v = trans (spread l b w v)
  (trans (cong (λ d → each (nums d) λ x → each (numbers l second x) λ y → each (numbers l third y) λ z → when (isn't w v (x , y , z)) ((x , y , z) ∷ [])) (left-is l first b))
  (each≡ (nums (after l first b)) λ x → trans (cong (λ d → each (nums d) λ y → each (numbers l third y) λ z → when (isn't w v (x , y , z)) ((x , y , z) ∷ [])) (left-is l second x))
    (each≡ (nums (after l second x)) λ y → cong (λ d → each (nums d) λ z → when (isn't w v (x , y , z)) ((x , y , z) ∷ [])) (left-is l third y))))

------------------------------------------------------------------------
-- 2. Which turns of a loop have rows

private
  absurd : {A : Set} → true ≡ false → A
  absurd ()

  some-++ : {A : Set} (xs ys : List A) → some (xs ++ ys) ≡ (some xs || some ys)
  some-++ []       ys = refl
  some-++ (_ ∷ _)  ys = refl

  or-none : (c : Bool) → (c || false) ≡ c
  or-none true  = refl
  or-none false = refl

  or-same : (c : Bool) → (c || c) ≡ c
  or-same true  = refl
  or-same false = refl

  or-not : (a c : Bool) → (not a || not c) ≡ not (a && c)
  or-not true  c = refl
  or-not false c = refl

  some-when : {A : Set} (c : Bool) (x : A) → some (when c (x ∷ [])) ≡ c
  some-when true  x = refl
  some-when false x = refl

-- If all turns agree on whether they have rows
some-same : {A : Set} (c : Bool) (d : Draw) (F : Nat → List A) → Every (λ u → some (F u) ≡ c) (nums d) → some (each (nums d) F) ≡ c
some-same c (fixed u) F (h , _) = trans (some-++ (F u) []) (trans (cong (_|| false) h) (or-none c))
some-same c (ask u d) F (h , r) = trans (some-++ (F u) (each (nums d) F)) (trans (cong (_|| some (each (nums d) F)) h) (trans (cong (c ||_) (some-same c d F r)) (or-same c)))

-- If a turn has rows unless its number has to go
some-gone : {A : Set} (S : Shape) (d : Draw) (F : Nat → List A) → Every (λ u → some (F u) ≡ not (hit S u)) (nums d) → some (each (nums d) F) ≡ not (gone S d)
some-gone S (fixed u) F (h , _) = trans (some-++ (F u) []) (trans (cong (_|| false) h) (or-none _))
some-gone S (ask u d) F (h , r) = trans (some-++ (F u) (each (nums d) F)) (trans (cong (_|| some (each (nums d) F)) h) (trans (cong (not (hit S u) ||_) (some-gone S d F r)) (or-not (hit S u) (gone S d))))

low-nums : (l : Answers) (w : Which) (b m : Nat) → m ≤ b → Every (_≤ b) (nums (after l w m))
low-nums l w b m h = every (λ u u≤ → ≤-trans u m b u≤ h) (nums (after l w m)) (offered-all (after l w m) (low (answer-to l w) m))

------------------------------------------------------------------------
-- 3. What has to go from each draw

record Cut (l : Answers) (b : Nat) (T : Row → Bool) : Set where
  constructor cut
  field
    Sx Sy Sz : Shape
    in-first  : (x : Nat) → x ≤ b → some (in-x (after l second) (after l third) T x) ≡ not (hit Sx x)
    in-second : (x y : Nat) → hit Sx x ≡ false → y ≤ b → some (in-y (after l second) (after l third) T x y) ≡ not (hit Sy y)
    in-third  : (x y z : Nat) → hit Sx x ≡ false → hit Sy y ≡ false → T (x , y , z) ≡ not (hit Sz z)
open Cut

cut-for : (l : Answers) (b : Nat) (w : Which) (v : Nat) → Cut l b (isn't w v)
cut-for l b first v = cut (one v) (under 0) (under 0)
  (λ x x≤ → some-same _ (after l second x) _ (all (after l second x) λ y → some-same _ (after l third y) _ (all (after l third y) λ z → some-when _ _)))
  (λ x y h y≤ → some-same true (after l third y) _ (all (after l third y) λ z → trans (some-when _ _) (cong not h)))
  (λ x y z h _ → cong not h)
  where
  all : {P : Nat → Set} (d : Draw) → ((u : Nat) → P u) → Every P (nums d)
  all d h = offered-all d (always h d)
cut-for l b second v = cut (empties (answer-to l second) (one v) b) (one v) (under 0)
  (λ x x≤ → trans (some-gone (one v) (after l second x) _ (all (after l second x) λ y → some-same _ (after l third y) _ (all (after l third y) λ z → some-when _ _)))
    (cong not (sym (empties-right (answer-to l second) (one v) b x x≤))))
  (λ x y h y≤ → some-same _ (after l third y) _ (all (after l third y) λ z → some-when _ _))
  (λ x y z _ h → cong not h)
  where
  all : {P : Nat → Set} (d : Draw) → ((u : Nat) → P u) → Every P (nums d)
  all d h = offered-all d (always h d)
cut-for l b third v = cut (empties (answer-to l second) sy b) sy (one v)
  (λ x x≤ → trans (some-gone sy (after l second x) _ (every (λ y y≤ → of-y x y y≤) _ (low-nums l second b x x≤))) (cong not (sym (empties-right (answer-to l second) sy b x x≤))))
  (λ x y _ y≤ → of-y x y y≤)
  (λ x y z _ _ → refl)
  where
  all : {P : Nat → Set} (d : Draw) → ((u : Nat) → P u) → Every P (nums d)
  all d h = offered-all d (always h d)
  sy = empties (answer-to l third) (one v) b
  of-y : (x y : Nat) → y ≤ b → some (in-y (after l second) (after l third) (isn't third v) x y) ≡ not (hit sy y)
  of-y x y y≤ = trans (some-gone (one v) (after l third y) _ (all (after l third y) λ z → some-when _ _)) (cong not (sym (empties-right (answer-to l third) (one v) b y y≤)))

------------------------------------------------------------------------
-- 4. From equal rows to equal draws

private
  sift-on : (p q : Nat → Bool) (xs : List Nat) → Every (λ x → p x ≡ q x) xs → sift p xs ≡ sift q xs
  sift-on p q []       _       = refl
  sift-on p q (x ∷ xs) (h , r) = trans (cong (λ c → when c (x ∷ []) ++ sift p xs) h) (cong (when (q x) (x ∷ []) ++_) (sift-on p q xs r))

  sifted : {P : Nat → Set} (p : Nat → Bool) (xs : List Nat) → Every P xs → Every (λ x → (p x ≡ true) × P x) (sift p xs)
  sifted p []       _       = tt
  sifted {P} p (x ∷ xs) (h , r) = every-++ (when (p x) (x ∷ [])) (by (p x) refl) (sifted p xs r)
    where
    by : (c : Bool) → p x ≡ c → Every (λ x → (p x ≡ true) × P x) (when c (x ∷ []))
    by true  e = (e , h) , tt
    by false _ = tt

  not-true : (c : Bool) → not c ≡ true → c ≡ false
  not-true false _ = refl
  not-true true  ()

  first-of second-of third-of : Row → Nat
  first-of (x , _)      = x
  second-of (_ , y , _) = y
  third-of (_ , _ , z)  = z

  turn-z : (Y Z : Nat → Draw) (T : Row → Bool) (x y : Nat) → Turn third-of (in-z Y Z T x y)
  turn-z Y Z T x y z = by (T (x , y , z))
    where
    by : (c : Bool) → Every (λ r → third-of r ≡ z) (when c ((x , y , z) ∷ []))
    by true  = refl , tt
    by false = tt

  turn-y : (Y Z : Nat → Draw) (T : Row → Bool) (x : Nat) → Turn second-of (in-y Y Z T x)
  turn-y Y Z T x y = every-each (nums (Z y)) _ (offered-all (Z y) (always (λ z → by (T (x , y , z)) z) (Z y)))
    where
    by : (c : Bool) (z : Nat) → Every (λ r → second-of r ≡ y) (when c ((x , y , z) ∷ []))
    by true  z = refl , tt
    by false z = tt

  turn-x : (Y Z : Nat → Draw) (T : Row → Bool) → Turn first-of (in-x Y Z T)
  turn-x Y Z T x = every-each (nums (Y x)) _ (offered-all (Y x) (always (λ y → every-each (nums (Z y)) _ (offered-all (Z y) (always (λ z → by (T (x , y , z)) y z) (Z y)))) (Y x)))
    where
    by : (c : Bool) (y z : Nat) → Every (λ r → first-of r ≡ x) (when c ((x , y , z) ∷ []))
    by true  y z = refl , tt
    by false y z = tt

  full : {A : Set} (d : Draw) (F : Nat → List A) → ((u : Nat) → some (F u) ≡ true) → some (each (nums d) F) ≡ true
  full d F h = some-same true d F (offered-all d (always h d))

-- For the answers l′ in place of l: in each branch that is left, the draws are the old ones without what has to go.
module Compared (l l′ : Answers) (b : Nat) (T : Row → Bool) (c : Cut l b T)
  (same : loops-of (after l′ second) (after l′ third) yes-to-all (after l′ first b) ≡ loops-of (after l second) (after l third) T (after l first b)) where

  private
    Y Z Y′ Z′ : Nat → Draw
    Y  = after l second
    Z  = after l third
    Y′ = after l′ second
    Z′ = after l′ third

    stage-of : (key : Row → Nat) (S : Shape) (F′ F : Nat → List Row) → Turn key F′ → Turn key F → ((u : Nat) → some (F′ u) ≡ true)
             → (w : Which) (m : Nat) → m ≤ b → ((u : Nat) → u ≤ b → some (F u) ≡ not (hit S u))
             → each (nums (after l′ w m)) F′ ≡ each (nums (after l w m)) F
             → Taken S (after l w m) (after l′ w m) × Every (λ u → (hit S u ≡ false) × (u ≤ b) × (F′ u ≡ F u)) (nums (after l′ w m))
    stage-of key S F′ F k′ k n w m m≤ h e = taken , rest
      where
      matched = stage key F′ F k′ k n (nums (after l′ w m)) (nums (after l w m)) (down _ m) (down _ m) e
      taken : Taken S (after l w m) (after l′ w m)
      taken = trans (fst matched) (sift-on _ _ _ (every h _ (low-nums l w b m m≤)))
      rest : Every (λ u → (hit S u ≡ false) × (u ≤ b) × (F′ u ≡ F u)) (nums (after l′ w m))
      rest = every (λ { u ((p , u≤) , q) → not-true (hit S u) p , u≤ , q }) _
        (both _ (subst (Every (λ u → (not (hit S u) ≡ true) × (u ≤ b))) (sym taken) (sifted _ _ (low-nums l w b m m≤))) (snd matched))

  Good-z : Nat → Set
  Good-z y = Taken (Sz c) (Z y) (Z′ y)

  Good-y : Nat → Set
  Good-y x = Taken (Sy c) (Y x) (Y′ x) × Every Good-z (nums (Y′ x))

  good-x : Taken (Sx c) (after l first b) (after l′ first b) × Every Good-y (nums (after l′ first b))
  good-x = fst at-x , every of-x _ (snd at-x)
    where
    at-x = stage-of first-of (Sx c) (in-x Y′ Z′ yes-to-all) (in-x Y Z T) (turn-x Y′ Z′ yes-to-all) (turn-x Y Z T)
      (λ x → full (Y′ x) _ λ y → full (Z′ y) _ λ z → refl) first b (≤-self b) (in-first c) same
    of-x : (x : Nat) → (hit (Sx c) x ≡ false) × (x ≤ b) × (in-x Y′ Z′ yes-to-all x ≡ in-x Y Z T x) → Good-y x
    of-x x (hx , x≤ , e) = fst at-y , every of-y _ (snd at-y)
      where
      at-y = stage-of second-of (Sy c) (in-y Y′ Z′ yes-to-all x) (in-y Y Z T x) (turn-y Y′ Z′ yes-to-all x) (turn-y Y Z T x)
        (λ y → full (Z′ y) _ λ z → refl) second x x≤ (λ y y≤ → in-second c x y hx y≤) e
      of-y : (y : Nat) → (hit (Sy c) y ≡ false) × (y ≤ b) × (in-y Y′ Z′ yes-to-all x y ≡ in-y Y Z T x y) → Good-z y
      of-y y (hy , y≤ , e) = fst (stage-of third-of (Sz c) (in-z Y′ Z′ yes-to-all x y) (in-z Y Z T x y) (turn-z Y′ Z′ yes-to-all x y) (turn-z Y Z T x y)
        (λ z → refl) third y y≤ (λ z _ → trans (some-when _ _) (in-third c x y z hx hy)) e)

------------------------------------------------------------------------
-- 5. At most one answer to each draw

New : Set
New = Maybe (Nat × Answer)

item : Which → New → Answers
item w nothing        = []
item w (just (k , a)) = ((w , k) , a) ∷ []

one-each : New → New → New → Answers
one-each p q r = item first p ++ (item second q ++ item third r)

private
  other-draw : (w w′ : Which) → (w ≡ w′ → ⊥) → (p : New) (l : Answers) (j : Nat) → answer-to (item w′ p ++ l) w j ≡ answer-to l w j
  other-draw w w′ n nothing        l j = refl
  other-draw w w′ n (just (k , a)) l j = by (same-draw w w′) (j ≟ k)
    where
    by : {Q : Set} (d : Dec (w ≡ w′)) (e : Dec Q) {x y : Maybe Bool} → if-both d e x y ≡ y
    by (yes e) _ = ⊥-elim (n e)
    by (no _)  _ = refl

  this-draw : (w : Which) (p : New) (l : Answers) (j : Nat) → answer-to (item w p ++ l) w j ≡ with-one p (answer-to l w) j
  this-draw w nothing        l j = refl
  this-draw w (just (k , a)) l j = is-put l w k a j

  put-on : (p : New) (f g : By-depth) → ((j : Nat) → f j ≡ g j) → (j : Nat) → with-one p f j ≡ with-one p g j
  put-on nothing        f g h j = h j
  put-on (just (k , a)) f g h j = by k f g h j
    where
    by : (k : Nat) (f g : By-depth) → ((j : Nat) → f j ≡ g j) → (j : Nat) → put k a f j ≡ put k a g j
    by zero    f g h zero    = refl
    by zero    f g h (suc j) = h (suc j)
    by (suc k) f g h zero    = h 0
    by (suc k) f g h (suc j) = by k (λ j → f (suc j)) (λ j → g (suc j)) (λ j → h (suc j)) j

  ++-assoc : (xs ys zs : Answers) → ((xs ++ ys) ++ zs) ≡ (xs ++ (ys ++ zs))
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  three : (p q r : New) (l : Answers) → (one-each p q r ++ l) ≡ (item first p ++ (item second q ++ (item third r ++ l)))
  three p q r l = trans (++-assoc (item first p) _ l) (cong (item first p ++_) (++-assoc (item second q) (item third r) l))

said-to : New → New → New → Which → New
said-to p q r first  = p
said-to p q r second = q
said-to p q r third  = r

one-each-says : (p q r : New) (l : Answers) (w : Which) (j : Nat) → answer-to (one-each p q r ++ l) w j ≡ with-one (said-to p q r w) (answer-to l w) j
one-each-says p q r l first j = trans (cong (λ l → answer-to l first j) (three p q r l)) (trans (this-draw first p _ j)
  (put-on p _ _ (λ j → trans (other-draw first second (λ ()) q _ j) (other-draw first third (λ ()) r l j)) j))
one-each-says p q r l second j = trans (cong (λ l → answer-to l second j) (three p q r l)) (trans (other-draw second first (λ ()) p _ j) (trans (this-draw second q _ j)
  (put-on q _ _ (λ j → other-draw second third (λ ()) r l j) j)))
one-each-says p q r l third j = trans (cong (λ l → answer-to l third j) (three p q r l)) (trans (other-draw third first (λ ()) p _ j) (trans (other-draw third second (λ ()) q _ j) (this-draw third r l j)))

each-on : {B : Set} (f g : Nat → List B) (xs : List Nat) → Every (λ x → f x ≡ g x) xs → each xs f ≡ each xs g
each-on f g []       _       = refl
each-on f g (x ∷ xs) (h , r) = trans (cong (_++ each xs f) h) (cong (g x ++_) (each-on f g xs r))

place : Which → Nat
place first  = 1
place second = 2
place third  = 3

private
  at-most-three : (p q r : New) → AtMost 3 (one-each p q r)
  at-most-three nothing  nothing  nothing  = tt
  at-most-three nothing  nothing  (just _) = tt
  at-most-three nothing  (just _) nothing  = tt
  at-most-three nothing  (just _) (just _) = tt
  at-most-three (just _) nothing  nothing  = tt
  at-most-three (just _) nothing  (just _) = tt
  at-most-three (just _) (just _) nothing  = tt
  at-most-three (just _) (just _) (just _) = tt

  at-most-two : (p q : New) {r : New} → r ≡ nothing → AtMost 2 (one-each p q r)
  at-most-two nothing  nothing  refl = tt
  at-most-two nothing  (just _) refl = tt
  at-most-two (just _) nothing  refl = tt
  at-most-two (just _) (just _) refl = tt

  at-most-one : (p : New) {q r : New} → q ≡ nothing → r ≡ nothing → AtMost 1 (one-each p q r)
  at-most-one nothing  refl refl = tt
  at-most-one (just _) refl refl = tt

one-each-is-enough : (l : Answers) (b : Nat) (w : Which) (v : Nat) (q : Answers) → Does l b w v q
                   → Σ New λ x → Σ New λ y → Σ New λ z → Does l b w v (one-each x y z) × AtMost (place w) (one-each x y z)
one-each-is-enough l b w v q h = p , fst of-y , fst of-z , does , few w refl
  where
  l′ = q ++ l
  c  = cut-for l b w v
  open Compared l l′ b (isn't w v) c (trans (sym (rows-are l′ b)) (trans h (wanted-are l b w v)))
  xs = nums (after l′ first b)
  ys = each xs λ x → nums (after l′ second x)
  good-ys : Every (Good-at (answer-to l second) (answer-to l′ second) (Sy c)) xs
  good-ys = every (λ _ → fst) xs (snd good-x)
  good-zs : Every (Good-at (answer-to l third) (answer-to l′ third) (Sz c)) ys
  good-zs = every-each xs _ (every (λ _ → snd) xs (snd good-x))
  of-x = one-answer (answer-to l first) (answer-to l′ first) (Sx c) (b ∷ []) (fst good-x , tt)
  of-y = one-answer (answer-to l second) (answer-to l′ second) (Sy c) xs good-ys
  of-z = one-answer (answer-to l third) (answer-to l′ third) (Sz c) ys good-zs
  p = fst of-x
  l″ = one-each p (fst of-y) (fst of-z) ++ l

  draw : (w : Which) (m : Nat) → leaves (with-one (said-to p (fst of-y) (fst of-z) w) (answer-to l w)) m ≡ after l′ w m → after l″ w m ≡ after l′ w m
  draw w m e = trans (leaves≡ _ _ m (one-each-says p (fst of-y) (fst of-z) l w)) e

  does : rows l″ b ≡ without l b w v
  does = trans (rows-are l″ b) (trans (cong (λ d → each (nums d) (in-x (after l″ second) (after l″ third) yes-to-all)) (draw first b (fst (snd of-x))))
    (trans (each-on _ _ xs (every
      (λ { x (ey , ez) → trans (cong (λ d → each (nums d) (in-y (after l″ second) (after l″ third) yes-to-all x)) (draw second x ey))
        (each-on _ _ _ (every (λ y e → cong (λ d → each (nums d) (in-z (after l′ second) (after l′ third) yes-to-all x y)) (draw third y e)) _ ez)) })
      xs (both xs (snd of-y) (each-every xs _ (snd of-z)))))
    (trans (sym (rows-are l′ b)) h)))

  few : (w′ : Which) → w′ ≡ w → AtMost (place w′) (one-each p (fst of-y) (fst of-z))
  few first  refl = at-most-one p (none-needed (answer-to l second) (answer-to l′ second) (Sy c) xs good-ys refl) (none-needed (answer-to l third) (answer-to l′ third) (Sz c) ys good-zs refl)
  few second refl = at-most-two p (fst of-y) (none-needed (answer-to l third) (answer-to l′ third) (Sz c) ys good-zs refl)
  few third  _    = at-most-three p (fst of-y) (fst of-z)
