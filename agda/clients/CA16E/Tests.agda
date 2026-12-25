{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: how terms are told apart, by their syntax and by what they return. The
-- answers are those of the source meaning; there is no fuel and no generator.
module CA16E.Tests where

open import Kics.Base
open import Kics.Bag using (each)
open import Meaning.Demand
open import Meaning.Answers using (⟦_⟧)
open import CA13F.Spec using (Three)

------------------------------------------------------------------------
-- A term written down from left to right. Nothing is left out but the types.

code  : ∀ {Γ τ} → Exp Γ τ → List Nat
code* : ∀ {Γ Δ} → Args Γ Δ → List Nat
private
  number : ∀ {Γ τ} → Var Γ τ → Nat
  number here      = zero
  number (there x) = suc (number x)
code (var x)     = 0 ∷ number x ∷ []
code zeroᵉ       = 1 ∷ []
code (sucᵉ e)    = 2 ∷ code e
code (pairᵉ a b) = 3 ∷ code a ++ code b
code (a ⁇ᵉ b)    = 4 ∷ code a ++ code b
code failᵉ       = 5 ∷ []
code (bindᵉ e b) = 6 ∷ code e ++ code b
code (call f as) = 7 ∷ code f ++ code* as
code (rec e z s) = 8 ∷ code e ++ code z ++ code s
code* ε          = 9 ∷ []
code* (as ▹ a)   = 10 ∷ code* as ++ code a

infix 5 _=?_
_=?_ : Nat → Nat → Bool
zero  =? zero  = true
suc m =? suc n = m =? n
_     =? _     = false

same-code : List Nat → List Nat → Bool
same-code []       []       = true
same-code (m ∷ ms) (n ∷ ns) = (m =? n) && same-code ms ns
same-code _        _        = false

------------------------------------------------------------------------
-- The answers for three numbers: each derivation of a whole pair, in the order of the choices

private
  number? : Natᵖ → Maybe Nat
  number? ⊥ᵖ       = nothing
  number? zeroᵖ    = just zero
  number? (sucᵖ p) with number? p
  ... | just n  = just (suc n)
  ... | nothing = nothing

  whole? : Part (nat ⊗ nat) → List (Nat × Nat)
  whole? none        = []
  whole? (pairᵖ p q) with number? p | number? q
  ... | just m | just n = (m , n) ∷ []
  ... | _      | _      = []

answers : Exp Three (nat ⊗ nat) → (first second third : Nat) → List (Nat × Nat)
answers e l m n = each (⟦ e ⟧ (((tt , wholeᴺ l) , wholeᴺ m) , wholeᴺ n)) λ y → whole? (snd y)

same-answers : List (Nat × Nat) → List (Nat × Nat) → Bool
same-answers []             []             = true
same-answers ((k , l) ∷ ps) ((m , n) ∷ qs) = (k =? m) && (l =? n) && same-answers ps qs
same-answers _              _              = false

------------------------------------------------------------------------
-- The triples of one sum, and then those of all sums below a limit

Values : Set
Values = Nat × Nat × Nat

private
  splits : Nat → List (Nat × Nat)
  splits zero    = (0 , 0) ∷ []
  splits (suc n) = (0 , suc n) ∷ each (splits n) λ { (a , b) → (suc a , b) ∷ [] }

  of-sum : Nat → List Values
  of-sum n = each (splits n) λ { (a , r) → each (splits r) λ { (b , c) → (a , b , c) ∷ [] } }

  below : Nat → Nat → List Values
  below k zero    = []
  below k (suc n) = of-sum k ++ below (suc k) n

  search : (Values → Bool) → List Values → Maybe Values
  search p []       = nothing
  search p (v ∷ vs) with p v
  ... | true  = just v
  ... | false = search p vs

  not : Bool → Bool
  not true  = false
  not false = true

-- The first triple with this property, smallest sum first
first-with : (Values → Bool) → (limit : Nat) → Maybe Values
first-with p limit = search p (below 0 limit)

first-values : Exp Three (nat ⊗ nat) → Exp Three (nat ⊗ nat) → (limit : Nat) → Maybe Values
first-values e f = first-with λ { (k , m , n) → not (same-answers (answers e k m n) (answers f k m n)) }

-- Do these terms have different answers, each two of them?
all-apart : List (Exp Three (nat ⊗ nat)) → Values → Bool
all-apart es (k , m , n) = pairwise (each es λ e → answers e k m n ∷ [])
  where
  differs : List (Nat × Nat) → List (List (Nat × Nat)) → Bool
  differs a []       = true
  differs a (b ∷ bs) = not (same-answers a b) && differs a bs
  pairwise : List (List (Nat × Nat)) → Bool
  pairwise []       = true
  pairwise (a ∷ as) = differs a as && pairwise as
