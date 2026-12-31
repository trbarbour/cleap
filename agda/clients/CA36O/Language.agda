{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36O, what computes: a small language for policies of CA35O's reader, run with an allowance of steps.
--
-- A program sees the budgets, the work that is left, and the length of the last page if that was refused, and
-- else 0. It has two variables, one operation for each assignment, and loops. So it can take as long as it
-- likes, and also for ever.
--
-- One step is one statement, one test, or the end of a block. Each is paid for first. Without a step left
-- the program is `undecided`, which is no grant, not even one of 0. The comparisons are counted, too: they are
-- those steps that compare two numbers.
module CA36O.Language where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA33O.Adaptive using (Last ; passed ; refused)
open import CA34O.Budgeted using (Budget ; budget)

data Input : Set where
  the-commands the-rows the-refusals the-work the-refused : Input

data Var : Set where
  x y : Var

data Atom : Set where
  num : Nat → Atom
  inp : Input → Atom
  var : Var → Atom

data Op : Set where
  plus minus : Op

data Statement : Set where
  _≔_[_]_            : Var → Atom → Op → Atom → Statement
  give               : Atom → Statement                                       -- the grant, and the end of the program
  when_<_then_else_  : Atom → Atom → (yes no : List Statement) → Statement
  while_<_do′_       : Atom → Atom → List Statement → Statement

Program : Set
Program = List Statement

record Inputs : Set where
  constructor inputs
  field
    of-budget  : Budget
    of-work    : Nat
    of-refused : Nat

record Vars : Set where
  constructor vars
  field
    of-x of-y : Nat

refused-length : Last → Nat
refused-length (passed _)      = 0
refused-length (refused _ n _) = n

value : Inputs → Vars → Atom → Nat
value i v           (num n)                               = n
value i (vars m n)  (var x)                               = m
value i (vars m n)  (var y)                               = n
value (inputs (budget k R F) w r) v (inp the-commands) = k
value (inputs (budget k R F) w r) v (inp the-rows)     = R
value (inputs (budget k R F) w r) v (inp the-refusals) = F
value (inputs (budget k R F) w r) v (inp the-work)     = w
value (inputs (budget k R F) w r) v (inp the-refused)  = r

calculate : Op → Nat → Nat → Nat
calculate plus  m n = m + n
calculate minus m n = m - n

assign : Var → Nat → Vars → Vars
assign x m (vars _ n) = vars m n
assign y n (vars m _) = vars m n

data Called : Set where
  decided   : (grant left compared : Nat) → Called
  undecided : (compared : Nat) → Called                    -- all steps are used

choose : {A : Set} → Bool → A → A → A
choose true  a b = a
choose false a b = b

module _ (i : Inputs) where

  -- What is still to be done: the blocks, the innermost first. A program without a `give` grants nothing.
  exec : (steps compared : Nat) → List Program → Vars → Called
  exec s       c []                                         v = decided 0 s c
  exec zero    c (_ ∷ _)                                    v = undecided c
  exec (suc s) c ([] ∷ k)                                   v = exec s c k v
  exec (suc s) c ((r ≔ a [ o ] b ∷ p) ∷ k)                  v = exec s c (p ∷ k) (assign r (calculate o (value i v a) (value i v b)) v)
  exec (suc s) c ((give a ∷ _) ∷ _)                         v = decided (value i v a) s c
  exec (suc s) c ((when a < b then q else r ∷ p) ∷ k)       v = exec s (suc c) (choose (value i v a < value i v b) q r ∷ p ∷ k) v
  exec (suc s) c ((while a < b do′ q ∷ p) ∷ k)              v = exec s (suc c) (choose (value i v a < value i v b) (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k)) v

call : Program → Budget → (work : Nat) → Last → (steps : Nat) → Called
call p b w l s = exec (inputs b w (refused-length l)) s 0 (p ∷ []) (vars 0 0)

grant-of : Called → Nat
grant-of (decided n _ _) = n
grant-of (undecided _)   = 0

is-decided : Called → Bool
is-decided (decided _ _ _) = true
is-decided (undecided _)   = false

------------------------------------------------------------------------
-- Some programs

always : Nat → Program
always n = give (num n) ∷ []

-- All rows that are left, or 1 after a refusal, but no more than can be checked with the work that is left:
-- CA35O's `affordable`.
checkable : Program
checkable = (x ≔ inp the-work [ minus ] num 2)
          ∷ (when num 0 < inp the-refused then (y ≔ num 1 [ plus ] num 0) ∷ [] else ((y ≔ inp the-rows [ plus ] num 0) ∷ []))
          ∷ (when var y < var x then give (var y) ∷ [] else (give (var x) ∷ [])) ∷ []

-- It counts to n, and then it grants g.
slow : (n g : Nat) → Program
slow n g = (x ≔ num 0 [ plus ] num 0) ∷ (while var x < num n do′ ((x ≔ var x [ plus ] num 1) ∷ [])) ∷ give (num g) ∷ []

-- All rows, and after a refusal half of what was asked for. The language can't divide, so it counts.
halving : Program
halving = (when num 0 < inp the-refused then [] else (give (inp the-rows) ∷ []))
        ∷ (y ≔ inp the-refused [ plus ] num 0)
        ∷ (while num 1 < var y do′ ((y ≔ var y [ minus ] num 2) ∷ (x ≔ var x [ plus ] num 1) ∷ []))
        ∷ give (var x) ∷ []

for-ever : Program
for-ever = (while num 0 < num 1 do′ []) ∷ []
