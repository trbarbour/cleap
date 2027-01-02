{-# OPTIONS --safe --cubical-compatible #-}

module CA39C.Last where

open import Kics.Base
open import Kics.Bag using (cong)
open import CA23F.Numbers using (≤-refl)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Nat using (_-_)
open import CA35B.Depths using (keeps; later; not-yes; and-left; and-right; both-true)

-- Compare continuations after the fixed prefix of compulsory stops.
-- At a short bound the draw returns zero without asking another question.
Answers = Nat → Maybe Bool

cap : Nat → Nat → Nat
cap zero k = 0
cap (suc x) zero = 0
cap (suc x) (suc k) = suc (cap x k)

shorten : (d : Answers) (m k x : Nat) → x ≤ m → keeps d m k ≡ true →
  keeps d x (cap x k) ≡ true
shorten d m k zero h p = refl
shorten d (suc m) zero (suc x) h p = p
shorten d (suc m) (suc k) (suc x) h p =
  both-true (and-left a b p) (shorten (later d) m k x h (and-right a b p))
  where
  a = not-yes (d 0)
  b = keeps (later d) m k

-- If each active continuation has exactly one survivor, all of its
-- depths are fixed by the choice on the longest active continuation.
Only : Answers → Nat → Nat → Set
Only d x i = (j : Nat) → j ≤ x → keeps d x j ≡ true → j ≡ i

fits : (x k : Nat) → cap x k ≤ x
fits zero k = tt
fits (suc x) zero = tt
fits (suc x) (suc k) = fits x k

forced : (d : Answers) (m k x i : Nat) → x ≤ m → keeps d m k ≡ true →
  Only d x i → cap x k ≡ i
forced d m k x i h p u = u (cap x k) (fits x k) (shorten d m k x h p)

-- Every proposed choice is attained with the same answers on every branch.
stop : Nat → Answers
stop zero i = just false
stop (suc k) zero = just true
stop (suc k) (suc i) = stop k i

attains : (x k : Nat) → keeps (stop k) x (cap x k) ≡ true
attains zero k = refl
attains (suc x) zero = refl
attains (suc x) (suc k) = attains x k

unique : (x k : Nat) → Only (stop k) x (cap x k)
unique zero k zero h p = refl
unique (suc x) zero zero h p = refl
unique (suc x) zero (suc j) h ()
unique (suc x) (suc k) zero h ()
unique (suc x) (suc k) (suc j) h p = cong suc (unique x k j h p)

-- Prefix entries either allow a stop as well as continuation, or
-- require continuation. The prefix is unchanged when moving the end.
prepend : List Bool → Answers → Answers
prepend [] d = d
prepend (b ∷ bs) d zero = if-open b
  where
  if-open : Bool → Maybe Bool
  if-open true = nothing
  if-open false = just true
prepend (b ∷ bs) d (suc i) = prepend bs d i

len : List Bool → Nat
len [] = 0
len (_ ∷ bs) = suc (len bs)

suffix : (bs : List Bool) (d : Answers) (x i : Nat) →
  keeps (prepend bs d) (len bs + x) (len bs + i) ≡ keeps d x i
suffix [] d x i = refl
suffix (true ∷ bs) d x i = suffix bs d x i
suffix (false ∷ bs) d x i = suffix bs d x i

unchanged : (bs : List Bool) (d e : Answers) (x i : Nat) → suc i ≤ len bs →
  keeps (prepend bs d) x i ≡ keeps (prepend bs e) x i
unchanged (_ ∷ bs) d e zero i h = refl
unchanged (b ∷ bs) d e (suc x) zero h = refl
unchanged (true ∷ bs) d e (suc x) (suc i) h = unchanged bs d e x i h
unchanged (false ∷ bs) d e (suc x) (suc i) h = unchanged bs d e x i h

-- In increasing x order the moving extra is the first one in its
-- row. The rest are fixed at smaller depths (larger y).
Point = Nat × Nat

-- Each group contains one changing point and the fixed points
-- after it, up to the next changing point. x is the residual bound.
Group = Nat × List Point

extras : Nat → List Group → Nat → List Point
extras l [] k = []
extras l ((x , rest) ∷ xs) k =
  (l + x , x - cap x k) ∷ (rest ++ extras l xs k)

data Lex : List Point → List Point → Set where
  end : Lex [] []
  equal : {p : Point} {xs ys : List Point} → Lex xs ys → Lex (p ∷ xs) (p ∷ ys)
  less : {x a b : Nat} {xs ys : List Point} → suc a ≤ b →
    Lex ((x , a) ∷ xs) ((x , b) ∷ ys)

prefix : (ps : List Point) {xs ys : List Point} → Lex xs ys → Lex (ps ++ xs) (ps ++ ys)
prefix [] h = h
prefix (p ∷ ps) h = equal (prefix ps h)

deeper : (x k l : Nat) → k ≤ l → (x - cap x l) ≤ (x - cap x k)
deeper zero k l h = tt
deeper (suc x) zero zero h = ≤-refl (suc x)
deeper (suc x) zero (suc l) h = up x (cap x l)
  where
  up : (i j : Nat) → (i - j) ≤ suc i
  up zero zero = tt
  up zero (suc j) = tt
  up (suc i) zero = up i 0
  up (suc i) (suc j) = weaken (i - j) (suc i) (up i j)
    where
    weaken : (a b : Nat) → a ≤ b → a ≤ suc b
    weaken zero b h = tt
    weaken (suc a) (suc b) h = weaken a b h
deeper (suc x) (suc k) (suc l) h = deeper x k l h

split : (a b : Nat) → a ≤ b → (a ≡ b) ⊎ (suc a ≤ b)
split zero zero h = inl refl
split zero (suc b) h = inr tt
split (suc a) (suc b) h with split a b h
... | inl e = inl (cong suc e)
... | inr q = inr q

cons : (x a b : Nat) {xs ys : List Point} → a ≤ b → Lex xs ys →
  Lex ((x , a) ∷ xs) ((x , b) ∷ ys)
cons x a b h p with split a b h
... | inl refl = equal p
... | inr q = less q

ordered : (l : Nat) (xs : List Group) (k m : Nat) → k ≤ m →
  Lex (extras l xs m) (extras l xs k)
ordered l [] k m h = end
ordered l ((x , rest) ∷ xs) k m h =
  cons (l + x) (x - cap x m) (x - cap x k) (deeper x k m h)
    (prefix rest (ordered l xs k m h))

earliest : (l m : Nat) (fixed : List Point) (xs : List Group) (k : Nat) → k ≤ m →
  Lex (fixed ++ extras l xs m) (fixed ++ extras l xs k)
earliest l m fixed xs k h = prefix fixed (ordered l xs k m h)
