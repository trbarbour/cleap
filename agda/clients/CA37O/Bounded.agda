{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, what computes: CA36O's programs, run with a largest number M besides the allowance of steps.
--
-- No number above M is ever made. A sum is checked first: m + n would be too large if M - m < n, and all of that is
-- at most M. A numeral of the program or an input is compared with M before it is used. If a number is too large the
-- program is `too-large`. That is neither a grant of 0 nor `undecided`: more steps don't help.
--
-- Each operation on numbers is noted, those for the checks too. What is kept of the notes is a parameter: the
-- client counts them, and CA37O.Costs lists them.
module CA37O.Bounded where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA33O.Adaptive using (Last)
open import CA34O.Budgeted using (Budget)
open import CA35O.Meter using (is-zero)
open import CA36O.Language using (Input ; Var ; Atom ; num ; inp ; var ; Op ; plus ; minus ; Statement ; _≔_[_]_ ; give ; when_<_then_else_ ; while_<_do′_ ;
                                  Program ; Inputs ; inputs ; Vars ; vars ; value ; assign ; choose ; refused-length)

-- One operation on two numbers
data Operation : Set where
  compare add subtract : (m n : Nat) → Operation

data Outcome (L : Set) : Set where
  decided   : (grant left : Nat) → L → Outcome L
  undecided : L → Outcome L                         -- all steps are used
  too-large : (left : Nat) → L → Outcome L

-- What follows is the same either way. But whoever asks for it works out b first.
after : {A : Set} → Bool → A → A
after true  a = a
after false a = a

module Run {L : Set} (note : Operation → L → L) (settled : Vars → L → Bool) (M : Nat) (i : Inputs) where

  -- Numerals and inputs are checked at each use. A variable never holds more than M.
  read : Vars → Atom → L → (Bool × Nat) × L
  read v (var r) l = (true , value i v (var r)) , l
  read v (num n) l = by (M < n)
    where
    by : Bool → (Bool × Nat) × L
    by true  = (false , 0) , note (compare M n) l
    by false = (true , n) , note (compare M n) l
  read v (inp a) l = by (M < n)
    where
    n = value i v (inp a)
    by : Bool → (Bool × Nat) × L
    by true  = (false , 0) , note (compare M n) l
    by false = (true , n) , note (compare M n) l

  -- `true` if the result is no larger than M
  result : Op → (m n : Nat) → L → (Bool × Nat) × L
  result minus m n l = (true , m - n) , note (subtract m n) l
  result plus  m n l = by ((M - m) < n)
    where
    by : Bool → (Bool × Nat) × L
    by true  = (false , 0) , note (compare (M - m) n) (note (subtract M m) l)
    by false = (true , m + n) , note (add m n) (note (compare (M - m) n) (note (subtract M m) l))

  exec    : (steps : Nat) → L → List Program → Vars → Outcome L
  first   : (steps : Nat) → Op → Var → Atom → List Program → Vars → (Bool × Nat) × L → Outcome L
  second  : (steps : Nat) → Op → Var → (m : Nat) → List Program → Vars → (Bool × Nat) × L → Outcome L
  put     : (steps : Nat) → Var → List Program → Vars → (Bool × Nat) × L → Outcome L
  granted : (steps : Nat) → (Bool × Nat) × L → Outcome L
  test    : (steps : Nat) → Atom → (yes no : List Program) → Vars → (Bool × Nat) × L → Outcome L
  tested  : (steps : Nat) → (m : Nat) → (yes no : List Program) → Vars → (Bool × Nat) × L → Outcome L
  exec s       l []                                    v = decided 0 s l
  exec zero    l (_ ∷ _)                               v = undecided l
  exec (suc s) l ([] ∷ k)                              v = exec s l k v
  exec (suc s) l ((r ≔ a [ o ] b ∷ p) ∷ k)             v = first s o r b (p ∷ k) v (read v a l)
  exec (suc s) l ((give a ∷ _) ∷ _)                    v = granted s (read v a l)
  exec (suc s) l ((when a < b then q else r ∷ p) ∷ k)  v = test s b (q ∷ p ∷ k) (r ∷ p ∷ k) v (read v a l)
  exec (suc s) l ((while a < b do′ q ∷ p) ∷ k)         v = test s b (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k) v (read v a l)
  first s o r b k v ((false , _) , l) = too-large s l
  first s o r b k v ((true  , m) , l) = second s o r m k v (read v b l)
  second s o r m k v ((false , _) , l) = too-large s l
  second s o r m k v ((true  , n) , l) = put s r k v (result o m n l)
  put s r k v ((false , _) , l) = too-large s l
  put s r k v ((true  , n) , l) = exec s l k (assign r n v)
  granted s ((false , _) , l) = too-large s l
  granted s ((true  , n) , l) = decided n s l
  test s b yes no v ((false , _) , l) = too-large s l
  test s b yes no v ((true  , m) , l) = tested s m yes no v (read v b l)
  tested s m yes no v ((false , _) , l) = too-large s l
  tested s m yes no v ((true  , n) , l) = after (settled v l) (exec s (note (compare m n) l) (choose (m < n) yes no) v)

------------------------------------------------------------------------
-- What the client counts: comparisons, and additions and subtractions

record Worked : Set where
  constructor worked
  field
    comparisons sums : Nat

counted : Operation → Worked → Worked
counted (compare _ _)  (worked c a) = worked (suc c) a
counted (add _ _)      (worked c a) = worked c (suc a)
counted (subtract _ _) (worked c a) = worked c (suc a)

-- To work this out both counts and both variables are needed. Without it a count is only a sum still to be done, and
-- it keeps the numbers of all operations until someone asks for it. Each loop has a test, and so nothing of
-- that kind lasts longer than a program without loops.
all-known : Vars → Worked → Bool
all-known (vars m n) (worked c a) = both (both (is-zero m) (is-zero n)) (both (is-zero c) (is-zero a))
  where
  both : Bool → Bool → Bool
  both true  true  = true
  both true  false = false
  both false true  = false
  both false false = true

Called : Set
Called = Outcome Worked

call-with : {L : Set} → (Operation → L → L) → (Vars → L → Bool) → L → (M : Nat) → Program → Budget → (work : Nat) → Last → (steps : Nat) → Outcome L
call-with note settled l M p b w last s = Run.exec note settled M (inputs b w (refused-length last)) s l (p ∷ []) (vars 0 0)

call : (M : Nat) → Program → Budget → (work : Nat) → Last → (steps : Nat) → Called
call = call-with counted all-known (worked 0 0)
