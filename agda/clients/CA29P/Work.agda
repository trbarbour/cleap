{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P, the cost of the comparison, by its recursion: how much `rows?` spends when one
-- comparison of m and n costs `price m n`. For the builtin that is one operation, whatever
-- the numbers are. For CA27L's `_is_` it is the number of its calls.
module CA29P.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose; +-assoc; +-comm; +-suc; +-mono)
open import CA13D.General using (size)
open import CA24H.Even using (pairs; zeros)
open import CA27L.Insert using (_is_)
open import CA29P.Recognise

Rows : Set
Rows = List (Nat × Nat)

module _ (price : Nat → Nat → Nat) where

  spent : Rows → Rows → Nat
  spent []             ws             = 0
  spent (_ ∷ _)        []             = 0
  spent ((x , y) ∷ vs) ((u , v) ∷ ws) = price x u + choose (x == u) (price y v + choose (y == v) (spent vs ws) 0) 0

  -- What `which` spends at most: one comparison with each slice that isn't empty
  in-all : (t b c : Nat) → Rows → Nat
  in-all t b c vs = spent vs (pairs t b c) + spent vs (zeros t b c)

------------------------------------------------------------------------
-- The builtin

one : Nat → Nat → Nat
one _ _ = 1

private
  at-most : (d : Bool) (m n : Nat) → m ≤ n → choose d m 0 ≤ n
  at-most true  m n l = l
  at-most false m n l = tt

twice : Rows → Nat
twice []       = 0
twice (_ ∷ vs) = 2 + twice vs

-- At most two operations for each row
spent-most : (vs ws : Rows) → spent one vs ws ≤ twice vs
spent-most []             ws             = tt
spent-most (_ ∷ _)        []             = tt
spent-most ((x , y) ∷ vs) ((u , v) ∷ ws) = at-most (x == u) (1 + choose (y == v) (spent one vs ws) 0) (1 + twice vs) (at-most (y == v) (spent one vs ws) (twice vs) (spent-most vs ws))

which-most : (t b c : Nat) (vs : Rows) → in-all one t b c vs ≤ twice vs + twice vs
which-most t b c vs = +-mono (spent one vs (pairs t b c)) (twice vs) (spent one vs (zeros t b c)) (twice vs) (spent-most vs (pairs t b c)) (spent-most vs (zeros t b c))

------------------------------------------------------------------------
-- CA27L's comparison

calls : Nat → Nat → Nat
calls zero    n       = 1
calls (suc m) zero    = 1
calls (suc m) (suc n) = suc (calls m n)

calls-self : (n : Nat) → calls n n ≡ suc n
calls-self zero    = refl
calls-self (suc n) = cong suc (calls-self n)

private
  ==-self : (n : Nat) → (n == n) ≡ true
  ==-self zero    = refl
  ==-self (suc n) = ==-self n

On : Nat → Rows → Set
On t []             = ⊤
On t ((x , y) ∷ vs) = ((x + y) ≡ t) × On t vs

times : Nat → Nat → Nat
times zero    k = 0
times (suc n) k = k + times n k

-- Rows of one line that are right cost t + 2 calls each. So the numeric value counts, and
-- for a line with all of its t + 1 rows the work is quadratic in t.
right-rows : (t : Nat) (vs : Rows) → On t vs → spent calls vs vs ≡ times (size vs) (t + 2)
right-rows t []             _       = refl
right-rows t ((x , y) ∷ vs) (e , o) =
  trans (cong (λ d → calls x x + choose d (calls y y + choose (y == y) (spent calls vs vs) 0) 0) (==-self x))
  (trans (cong (λ d → calls x x + (calls y y + choose d (spent calls vs vs) 0)) (==-self y))
  (trans (sym (+-assoc (calls x x) (calls y y) _))
  (trans (cong (_+ spent calls vs vs) one-row)
         (cong ((t + 2) +_) (right-rows t vs o)))))
  where
  one-row : calls x x + calls y y ≡ t + 2
  one-row = trans (cong (calls x x +_) (calls-self y)) (trans (cong (_+ suc y) (calls-self x)) (trans (cong suc (+-suc x y)) (trans (cong (λ n → suc (suc n)) e) (+-comm 2 t))))
