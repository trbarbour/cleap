{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F, a guarded query as syntax: some draws, each a call of a certified function
-- on sums, and then the test of a target against a sum, with a pair of sums behind it.
-- `exp` is its source term and `run` its lifted program, at the places in the supply that
-- the generator uses. The target is typed as a parameter of the query, so a number that
-- the query draws can't be one.
module CA19F.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Supply; Tree; left; right; sameID)
open import Kics.Types
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minusᴸ; minusᴱ; settledᴸ; settledᴱ)
open import CA18B.Syntax using (Sum; term) renaming (run to run-sum)
open import CA18B.Hints using (key; unknown-of; size; keysᴺ)

private variable
  Γ Φ : Ctx

------------------------------------------------------------------------
-- The arguments of a call, the last one outermost

infixl 4 _▹ˢ_
data Sums (Γ : Ctx) : Ctx → Set where
  εˢ   : Sums Γ ∅
  _▹ˢ_ : Sums Γ Φ → Sum Γ → Sums Γ (Φ ▸ nat)

args : Sums Γ Φ → Args Γ Φ
args εˢ        = ε
args (as ▹ˢ a) = args as ▹ term a

-- The place behind these arguments
behind : Sums Γ Φ → Supply → Supply
behind εˢ        s = s
behind (as ▹ˢ a) s = right (behind as s)

run-args : Sums Γ Φ → Supply → Envᴸ Γ → Envᴸ Φ
run-args εˢ        s γ = tt
run-args (as ▹ˢ a) s γ = run-args as s γ , run-sum a (left (behind as s)) γ

------------------------------------------------------------------------
-- Programs. A draw names the source term of its function and the lifted function. That the
-- two belong together isn't assumed: each stands in one of the package's two equations.

data Program (Γ : Ctx) : Set where
  draw : (f : Exp Φ nat) (fᴸ : Supply → Curried Φ Natᴸ) → Sums Γ Φ → Program (Γ ▸ nat) → Program Γ
  test : (sum first second : Sum Γ) → Program Γ

exp : Program Γ → Var Γ nat → Exp Γ (nat ⊗ nat)
exp (draw f _ as P) t = bindᵉ (call f (args as)) (exp P (there t))
exp (test g a b)    t = call settledᴱ (ε ▹ call minusᴱ (ε ▹ var t ▹ term g) ▹ pairᵉ (term a) (term b))

run : Program Γ → Var Γ nat → Supply → Envᴸ Γ → Pairᴸ
run (draw {Φ} _ f as P) t s γ = run P (there t) (right s) (γ , apply Φ (f (left (left s))) (run-args as (right (left s)) γ))
run (test g a b)        t s γ = settledᴸ (left s) (minusᴸ (left (left (right s))) (valueᴸ t γ) (run-sum g (left (right (right (left (right s))))) γ))
  (pairᴸ (run-sum a (left (left (right (right s)))) γ) (run-sum b (left (right (left (right (right s))))) γ))

------------------------------------------------------------------------
-- What the query has when it comes to the test: CA18B's guard, with its numbers

record Point : Set where
  constructor point
  field
    {scope} : Ctx
    sum     : Sum scope
    supply  : Supply
    numbers : Envᴸ scope
    after   : Pairᴸ

at-test : Program Γ → Supply → Envᴸ Γ → Point
at-test (draw {Φ} _ f as P) s γ = at-test P (right s) (γ , apply Φ (f (left (left s))) (run-args as (right (left s)) γ))
at-test (test g a b)        s γ = point g s γ (pairᴸ (run-sum a (left (left (right (right s)))) γ) (run-sum b (left (right (left (right (right s))))) γ))

------------------------------------------------------------------------
-- The solver's unknowns: the keys of all numbers around the test, each once. A number that
-- depends on another one repeats its keys.

keysᴱ : (Γ : Ctx) → Envᴸ Γ → List ID
keysᴱ ∅             γ       = []
keysᴱ (Γ ▸ nat)     (γ , a) = keysᴱ Γ γ ++ keysᴺ a
keysᴱ (Γ ▸ (_ ⊗ _)) (γ , _) = keysᴱ Γ γ

unless-there : {A : Set} → Maybe A → ID → List ID → List ID
unless-there (just _) i ks = ks
unless-there nothing  i ks = i ∷ ks

-- `ks` is an argument, so that it is computed once.
with-key : ID → List ID → List ID
with-key i ks = unless-there (unknown-of ks i) i ks

distinct : List ID → List ID
distinct []       = []
distinct (i ∷ ks) = with-key i (distinct ks)

keys-of : Point → List ID
keys-of P = distinct (keysᴱ (Point.scope P) (Point.numbers P))

------------------------------------------------------------------------
-- Is the target known, that is, a number without a choice?

suc-of : Maybe Nat → Maybe Nat
suc-of nothing  = nothing
suc-of (just n) = just (suc n)

numeral? : Natᴸ → Maybe Nat
numeral? zeroᴸ           = just zero
numeral? (sucᴸ a)        = suc-of (numeral? a)
numeral? (choiceᴺ _ _ _) = nothing
numeral? failᴺ           = nothing
