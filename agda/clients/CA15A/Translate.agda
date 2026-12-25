{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15A, the translation. CA14C's rows have the first bit drawn in front. CA13H's
-- valuations have the newest unknown at the end. Here the first bit drawn becomes the
-- OLDEST unknown, and a condition becomes a problem for the store.
module CA15A.Translate where

open import Kics.Base
open import Kics.Bag using (_≅_; iso; to; from; sym; trans; cong; subst)
open import CA14C.Program
open import CA14C.Paths using (reflect)
import CA13H.Language as S
open S using (Val; _is_; _≢_; _⇔_)
open import CA13H.Brute using (same; passes; passes-all)
open import CA13H.Enumerate using (passes-all-⇔)

------------------------------------------------------------------------
-- 1. Rows and valuations

-- A row with one more bit, drawn last
then-last : (n : Nat) → Bits n → Bool → Bits (suc n)
then-last zero    _       b = b , tt
then-last (suc n) (c , β) b = c , then-last n β b

-- A valuation with one more unknown, older than all
with-oldest : (n : Nat) → Bool → Val n → Val (suc n)
with-oldest zero    b _       = tt , b
with-oldest (suc n) b (ρ , c) = with-oldest n b ρ , c

row : (n : Nat) → Val n → Bits n
row zero    _       = tt
row (suc n) (ρ , b) = then-last n (row n ρ) b

aged : (n : Nat) → Bits n → Val n
aged zero    _       = tt
aged (suc n) (b , β) = with-oldest n b (aged n β)

row-oldest : (n : Nat) (b : Bool) (ρ : Val n) → row (suc n) (with-oldest n b ρ) ≡ (b , row n ρ)
row-oldest zero    b _       = refl
row-oldest (suc n) b (ρ , c) = cong (λ β → then-last (suc n) β c) (row-oldest n b ρ)

aged-last : (n : Nat) (β : Bits n) (b : Bool) → aged (suc n) (then-last n β b) ≡ (aged n β , b)
aged-last zero    _       b = refl
aged-last (suc n) (c , β) b = cong (with-oldest (suc n) c) (aged-last n β b)

row-aged : (n : Nat) (β : Bits n) → row n (aged n β) ≡ β
row-aged zero    _       = refl
row-aged (suc n) (b , β) = trans (row-oldest n b (aged n β)) (cong (b ,_) (row-aged n β))

aged-row : (n : Nat) (ρ : Val n) → aged n (row n ρ) ≡ ρ
aged-row zero    _       = refl
aged-row (suc n) (ρ , b) = trans (aged-last n (row n ρ) b) (cong (_, b) (aged-row n ρ))

rows≅ : (n : Nat) → Bits n ≅ Val n
rows≅ n = iso (aged n) (row n) (row-aged n) (aged-row n)

------------------------------------------------------------------------
-- 2. The unknowns, with the order reversed

oldest : (n : Nat) → S.Var (suc n)
oldest zero    = inl tt
oldest (suc n) = inr (oldest n)

-- The same unknown beside an older one
newer : (n : Nat) → S.Var n → S.Var (suc n)
newer (suc n) (inl _) = inl tt
newer (suc n) (inr x) = inr (newer n x)

age : (n : Nat) → Var n → S.Var n
age (suc n) (inl _) = oldest n
age (suc n) (inr x) = newer n (age n x)

look-oldest : (n : Nat) (b : Bool) (ρ : Val n) → S.look (suc n) (with-oldest n b ρ) (oldest n) ≡ b
look-oldest zero    b _       = refl
look-oldest (suc n) b (ρ , c) = look-oldest n b ρ

look-newer : (n : Nat) (b : Bool) (ρ : Val n) (x : S.Var n) → S.look (suc n) (with-oldest n b ρ) (newer n x) ≡ S.look n ρ x
look-newer (suc n) b (ρ , c) (inl _) = refl
look-newer (suc n) b (ρ , c) (inr x) = look-newer n b ρ x

look-aged : (n : Nat) (β : Bits n) (x : Var n) → S.look n (aged n β) (age n x) ≡ look n β x
look-aged (suc n) (b , β) (inl _) = look-oldest n b (aged n β)
look-aged (suc n) (b , β) (inr x) = trans (look-newer n b (aged n β) (age n x)) (look-aged n β x)

look-row : (n : Nat) (ρ : Val n) (x : Var n) → look n (row n ρ) x ≡ S.look n ρ (age n x)
look-row n ρ x = trans (sym (look-aged n (row n ρ) x)) (cong (λ ρ → S.look n ρ (age n x)) (aged-row n ρ))

------------------------------------------------------------------------
-- 3. Conditions. CA13H's constraints all speak of an unknown. So a condition on two
-- constants is decided here, and a false one leaves no problem at all: with no unknowns
-- every problem has a solution, and the store couldn't say it.

data Part (n : Nat) : Set where
  sure never : Part n
  told       : S.Atom n → Part n

when-true : {n : Nat} → Bool → Part n
when-true true  = sure
when-true false = never

part : (n : Nat) → Atom n → Part n
part n (bit a ≐ bit b) = when-true (same-bit a b)
part n (bit a ≐ var y) = told (age n y is a)
part n (var x ≐ bit b) = told (age n x is b)
part n (var x ≐ var y) = told (age n x S.≐ age n y)
part n (bit a ≠ bit b) = when-true (same-bit a (flip b))
part n (bit a ≠ var y) = told (age n y is flip a)
part n (var x ≠ bit b) = told (age n x is flip b)
part n (var x ≠ var y) = told (age n x ≢ age n y)

and-also : {n : Nat} → Part n → Maybe (S.Problem n) → Maybe (S.Problem n)
and-also sure     r         = r
and-also never    r         = nothing
and-also (told c) nothing   = nothing
and-also (told c) (just cs) = just (c ∷ cs)

problem : (n : Nat) → Guards n → Maybe (S.Problem n)
problem n []       = just []
problem n (g ∷ gs) = and-also (part n g) (problem n gs)

------------------------------------------------------------------------
-- 4. A valuation passes the problem exactly when its row passes the condition

passes-part : (n : Nat) → Part n → Val n → Bool
passes-part n sure     ρ = true
passes-part n never    ρ = false
passes-part n (told c) ρ = passes n c ρ

passes? : (n : Nat) → Maybe (S.Problem n) → Val n → Bool
passes? n nothing   ρ = false
passes? n (just cs) ρ = passes-all n cs ρ

private
  tests : (a b : Bool) → same a b ≡ same-bit a b
  tests true  true  = refl
  tests true  false = refl
  tests false true  = refl
  tests false false = refl

  swapped : (a b : Bool) → same b a ≡ same-bit a b
  swapped true  true  = refl
  swapped true  false = refl
  swapped false true  = refl
  swapped false false = refl

  differ : (a b : Bool) → same b (flip a) ≡ same-bit a (flip b)
  differ true  true  = refl
  differ true  false = refl
  differ false true  = refl
  differ false false = refl

  unlike : (a b : Bool) → CA13H.Brute.flip (same a b) ≡ same-bit a (flip b)
  unlike true  true  = refl
  unlike true  false = refl
  unlike false true  = refl
  unlike false false = refl

  constant : (n : Nat) (ρ : Val n) (b : Bool) → passes-part n (when-true b) ρ ≡ b
  constant n ρ true  = refl
  constant n ρ false = refl

  two : (f : Bool → Bool → Bool) {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  never-and : (b : Bool) → false ≡ (b && false)
  never-and true  = refl
  never-and false = refl

part-right : (n : Nat) (g : Atom n) (ρ : Val n) → passes-part n (part n g) ρ ≡ check n (row n ρ) g
part-right n (bit a ≐ bit b) ρ = constant n ρ (same-bit a b)
part-right n (bit a ≐ var y) ρ = trans (swapped a _) (cong (same-bit a) (sym (look-row n ρ y)))
part-right n (var x ≐ bit b) ρ = trans (tests _ b) (cong (λ a → same-bit a b) (sym (look-row n ρ x)))
part-right n (var x ≐ var y) ρ = trans (tests _ _) (two same-bit (sym (look-row n ρ x)) (sym (look-row n ρ y)))
part-right n (bit a ≠ bit b) ρ = constant n ρ (same-bit a (flip b))
part-right n (bit a ≠ var y) ρ = trans (differ a _) (cong (λ b → same-bit a (flip b)) (sym (look-row n ρ y)))
part-right n (var x ≠ bit b) ρ = trans (tests _ (flip b)) (cong (λ a → same-bit a (flip b)) (sym (look-row n ρ x)))
part-right n (var x ≠ var y) ρ = trans (unlike _ _) (two (λ a b → same-bit a (flip b)) (sym (look-row n ρ x)) (sym (look-row n ρ y)))

and-also-right : (n : Nat) (p : Part n) (r : Maybe (S.Problem n)) (ρ : Val n) → passes? n (and-also p r) ρ ≡ (passes-part n p ρ && passes? n r ρ)
and-also-right n sure     r         ρ = refl
and-also-right n never    r         ρ = refl
and-also-right n (told c) nothing   ρ = never-and (passes n c ρ)
and-also-right n (told c) (just cs) ρ = refl

problem-right : (n : Nat) (gs : Guards n) (ρ : Val n) → passes? n (problem n gs) ρ ≡ satisfies n gs (row n ρ)
problem-right n []       ρ = refl
problem-right n (g ∷ gs) ρ = trans (and-also-right n (part n g) (problem n gs) ρ) (two _&&_ (part-right n g ρ) (problem-right n gs ρ))

-- The same as propositions, in both directions
Says : (n : Nat) → Maybe (S.Problem n) → Val n → Set
Says n nothing   ρ = ⊥
Says n (just cs) ρ = S.All n ρ cs

says-passes : (n : Nat) (r : Maybe (S.Problem n)) (ρ : Val n) → Says n r ρ ⇔ (passes? n r ρ ≡ true)
says-passes n nothing   ρ = (λ ()) , λ ()
says-passes n (just cs) ρ = let f , g = passes-all-⇔ n cs ρ in g , f

same-meaning : (n : Nat) (gs : Guards n) (ρ : Val n) → Says n (problem n gs) ρ ⇔ Sat n (row n ρ) gs
same-meaning n gs ρ = let f , g = says-passes n (problem n gs) ρ ; e = problem-right n gs ρ ; r = reflect n gs (row n ρ) in
  (λ s → to r (trans (sym e) (f s))) , λ s → g (trans e (from r s))
