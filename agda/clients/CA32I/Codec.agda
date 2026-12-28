{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32I, typed codecs. A codec writes a value as numbers in front of others, reads one from the
-- front, and has two proofs: that what it wrote is read back with nothing else taken, and that what
-- follows doesn't change what it writes. Codecs are put together with their proofs, so a larger
-- format is right by construction.
module CA32I.Codec where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Row ; Var ; Term ; bit ; var ; Atom ; _≐_ ; _≠_)

private variable
  X Y : Set

assoc : (as bs cs : List X) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
assoc []       bs cs = refl
assoc (a ∷ as) bs cs = cong (a ∷_) (assoc as bs cs)

infixl 1 _then_
_then_ : Maybe X → (X → Maybe Y) → Maybe Y
nothing then k = nothing
just x  then k = k x

record Codec (X : Set) : Set where
  constructor codec
  field
    put   : X → List Nat → List Nat
    get   : List Nat → Maybe (X × List Nat)
    right : (x : X) (ns : List Nat) → get (put x ns) ≡ just (x , ns)
    front : (x : X) (ns : List Nat) → put x ns ≡ put x [] ++ ns
open Codec public

------------------------------------------------------------------------
-- 1. Building blocks

number : Codec Nat
number = codec _∷_ first (λ _ _ → refl) λ _ _ → refl
  where
  first : List Nat → Maybe (Nat × List Nat)
  first []       = nothing
  first (n ∷ ns) = just (n , ns)

nil : Codec ⊤
nil = codec (λ _ ns → ns) (λ ns → just (tt , ns)) (λ _ _ → refl) λ _ _ → refl

-- A value and then one whose format may depend on it
infixr 4 _and-then_
_and-then_ : {Y : X → Set} → Codec X → ((x : X) → Codec (Y x)) → Codec (Σ X Y)
_and-then_ {X} {Y} c d = codec (λ (x , y) ns → put c x (put (d x) y ns)) (λ ns → get c ns then second)
  (λ (x , y) ns → trans (cong (_then second) (right c x (put (d x) y ns))) (cong (_then λ (y , ms) → just ((x , y) , ms)) (right (d x) y ns)))
  λ (x , y) ns → trans (front c x (put (d x) y ns)) (trans (cong (put c x [] ++_) (front (d x) y ns))
    (trans (sym (assoc (put c x []) (put (d x) y []) ns)) (cong (_++ ns) (sym (front c x (put (d x) y []))))))
  where
  second : X × List Nat → Maybe (Σ X Y × List Nat)
  second (x , ns) = get (d x) ns then λ (y , ms) → just ((x , y) , ms)

infixr 4 _and_
_and_ : Codec X → Codec Y → Codec (X × Y)
c and d = c and-then λ _ → d

-- Through another type. Not every value there has to come from here.
through : (to : X → Y) (from : Y → Maybe X) → ((x : X) → from (to x) ≡ just x) → Codec Y → Codec X
through to from back c = codec (λ x → put c (to x)) (λ ns → get c ns then turned)
  (λ x ns → trans (cong (_then turned) (right c (to x) ns)) (cong (_then λ x → just (x , ns)) (back x))) λ x ns → front c (to x) ns
  where
  turned : _ × List Nat → Maybe (_ × List Nat)
  turned (y , ns) = from y then λ x → just (x , ns)

times : (n : Nat) → Codec X → Codec (Row X n)
times zero    c = nil
times (suc n) c = c and times n c

-- How many there are, and then each of them
listed : Codec X → Codec (List X)
listed {X} c = through to (λ (n , r) → just (from n r)) (λ xs → cong just (back xs)) (number and-then λ n → times n c)
  where
  to : List X → Σ Nat (Row X)
  to []       = zero , tt
  to (x ∷ xs) = suc (fst (to xs)) , (x , snd (to xs))
  from : (n : Nat) → Row X n → List X
  from zero    _       = []
  from (suc n) (x , r) = x ∷ from n r
  back : (xs : List X) → from (fst (to xs)) (snd (to xs)) ≡ xs
  back []       = refl
  back (x ∷ xs) = cong (x ∷_) (back xs)

------------------------------------------------------------------------
-- 2. Bits, names, decisions, guards

one-bit : Codec Bool
one-bit = through to from (λ { false → refl ; true → refl }) number
  where
  to : Bool → Nat
  to false = 0
  to true  = 1
  from : Nat → Maybe Bool
  from 0 = just false
  from 1 = just true
  from _ = nothing

name : Codec ID
name = listed one-bit

decisions : Codec Decisions
decisions = listed (name and one-bit)

-- 0 and 1 are the bits, and 2 + x is the position x. Only a position of the row is read.
term : (n : Nat) → Codec (Term n)
term n = through to from back number
  where
  place : (n : Nat) → Var n → Nat
  place (suc n) (inl _) = 0
  place (suc n) (inr x) = suc (place n x)
  find : (n : Nat) → Nat → Maybe (Var n)
  find zero    _       = nothing
  find (suc n) zero    = just (inl tt)
  find (suc n) (suc k) = find n k then λ x → just (inr x)
  found : (n : Nat) (x : Var n) → find n (place n x) ≡ just x
  found (suc n) (inl _) = refl
  found (suc n) (inr x) = cong (_then λ x → just (inr x)) (found n x)
  to : Term n → Nat
  to (bit false) = 0
  to (bit true)  = 1
  to (var x)     = suc (suc (place n x))
  from : Nat → Maybe (Term n)
  from 0             = just (bit false)
  from 1             = just (bit true)
  from (suc (suc k)) = find n k then λ x → just (var x)
  back : (t : Term n) → from (to t) ≡ just t
  back (bit false) = refl
  back (bit true)  = refl
  back (var x)     = cong (_then λ x → just (var x)) (found n x)

-- Is it `≠`? Then the two sides.
atom : (n : Nat) → Codec (Atom n)
atom n = through to (λ x → just (from x)) (λ { (_ ≐ _) → refl ; (_ ≠ _) → refl }) (one-bit and (term n and term n))
  where
  to : Atom n → Bool × (Term n × Term n)
  to (s ≐ t) = false , (s , t)
  to (s ≠ t) = true , (s , t)
  from : Bool × (Term n × Term n) → Atom n
  from (false , (s , t)) = s ≐ t
  from (true  , (s , t)) = s ≠ t

------------------------------------------------------------------------
-- 3. What every codec gives

once : {a b : X} → just a ≡ just b → a ≡ b
once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

-- Two values with the same numbers in front are the same, and so is what follows.
no-two : (c : Codec X) {x y : X} {ms ns : List Nat} → put c x ms ≡ put c y ns → (x ≡ y) × (ms ≡ ns)
no-two c {x} {y} {ms} {ns} e = cong fst both , cong snd both
  where
  both : (x , ms) ≡ (y , ns)
  both = once (trans (sym (right c x ms)) (trans (cong (get c) e) (right c y ns)))
