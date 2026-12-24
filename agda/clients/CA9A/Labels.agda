{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9A, part 1. Which observations of a labelled choice determine the conversion between two encodings of it?
module CA9A.Labels where

open import Kics.Base
open import Kics.Bag using (_≅_; to; from; from-to; sym; trans; cong)
open import Interface.Choice
open import CA9A.Canonical

------------------------------------------------------------------------
-- The observation law, for any function. No inverse is assumed.

KeepsMap : (Side → Code) → Set₁
KeepsMap f = {B : Set} (s : Side) (l r : B) → pickCode (f s) l r ≡ pickSide s l r

-- CA7's law is this one, for the forward map: by definition, so both directions are the identity.
keeps→map : (c : Side ≅ Code) → Keeps c → KeepsMap (to c)
keeps→map c k = k

map→keeps : (c : Side ≅ Code) → KeepsMap (to c) → Keeps c
map→keeps c k = k

-- A code is rebuilt from its answer to one question: which of the two codes?
rebuild : (c : Code) → pickCode c c0 c1 ≡ c
rebuild c0 = refl
rebuild c1 = refl

labels : (s : Side) → pickSide s c0 c1 ≡ straightTo s
labels left  = refl
labels right = refl

-- So one instance of the law, at the codes themselves, gives the map ...
one-question : (f : Side → Code) → ((s : Side) → pickCode (f s) c0 c1 ≡ pickSide s c0 c1)
             → (s : Side) → f s ≡ straightTo s
one-question f law s = trans (sym (rebuild (f s))) (trans (law s) (labels s))

keeps→straight : (f : Side → Code) → KeepsMap f → (s : Side) → f s ≡ straightTo s
keeps→straight f law = one-question f (λ s → law s c0 c1)

-- ... and the map gives every instance.
straight→keeps : (f : Side → Code) → ((s : Side) → f s ≡ straightTo s) → KeepsMap f
straight→keeps f same s l r = trans (cong (λ c → pickCode c l r) (same s)) (straight-keeps s l r)

-- For a correspondence the law settles the inverse too.
keeps→inverse : (c : Side ≅ Code) → Keeps c → (d : Code) → from c d ≡ straightFrom d
keeps→inverse c law c0 = trans (cong (from c) (sym (keeps→straight (to c) law left)))  (from-to c left)
keeps→inverse c law c1 = trans (cong (from c) (sym (keeps→straight (to c) law right))) (from-to c right)

------------------------------------------------------------------------
-- Uniformity in the result. This is a hypothesis about a selector, never read off its type.

Selector : Set₁
Selector = {B : Set} → B → B → B

Natural : Selector → Set₁
Natural choose = {B C : Set} (k : B → C) (l r : B) → k (choose l r) ≡ choose (k l) (k r)

pickSide-natural : (s : Side) → Natural (pickSide s)
pickSide-natural left  k l r = refl
pickSide-natural right k l r = refl

pickCode-natural : (c : Code) → Natural (pickCode c)
pickCode-natural c0 k l r = refl
pickCode-natural c1 k l r = refl

-- The generic question: ask the selector for a side. Its other answers are images of that one.
asked : Selector → Side
asked choose = choose left right

determined : (choose : Selector) → Natural choose
           → {B : Set} (l r : B) → choose l r ≡ pickSide (asked choose) l r
determined choose natural l r = sym (natural (λ s → pickSide s l r) left right)

rebuild-side : (s : Side) → asked (pickSide s) ≡ s
rebuild-side left  = refl
rebuild-side right = refl

asked-unique : (choose : Selector) (s : Side) → ({B : Set} (l r : B) → choose l r ≡ pickSide s l r) → s ≡ asked choose
asked-unique choose s explains = trans (sym (rebuild-side s)) (sym (explains left right))

------------------------------------------------------------------------
-- The crossed map: invertible, natural, and right whenever both branches are equal.

crossed-natural : (s : Side) → Natural (pickCode (crossedTo s))
crossed-natural s = pickCode-natural (crossedTo s)

crossed-equal-branches : {B : Set} (s : Side) (b : B) → pickCode (crossedTo s) b b ≡ pickSide s b b
crossed-equal-branches left  b = refl
crossed-equal-branches right b = refl

-- It passes a test only if the two branches are equal ...
crossed-only-equal : {B : Set} (l r : B) → ((s : Side) → pickCode (crossedTo s) l r ≡ pickSide s l r) → l ≡ r
crossed-only-equal l r passes = passes right

-- ... so it fails the law at any two unequal labels. And one such pair is already a complete test for any map.
crossed-fails : {B : Set} (l r : B) → (l ≡ r → ⊥) → ((s : Side) → pickCode (crossedTo s) l r ≡ pickSide s l r) → ⊥
crossed-fails l r differ passes = differ (crossed-only-equal l r passes)

any-two-labels : {B : Set} (l r : B) → (l ≡ r → ⊥) → (f : Side → Code)
               → ((s : Side) → pickCode (f s) l r ≡ pickSide s l r) → (s : Side) → f s ≡ straightTo s
any-two-labels l r differ f passes left  with f left  | passes left
... | c0 | _ = refl
... | c1 | p = ⊥-elim (differ (sym p))
any-two-labels l r differ f passes right with f right | passes right
... | c0 | p = ⊥-elim (differ p)
... | c1 | _ = refl

------------------------------------------------------------------------
-- The same comparison from two labelled injections: a coproduct of two units.

record TwoLabels : Set₁ where
  field
    Carrier : Set
    in₀ in₁ : ⊤ → Carrier
    case    : {B : Set} → (⊤ → B) → (⊤ → B) → Carrier → B
    case₀   : {B : Set} (f g : ⊤ → B) (t : ⊤) → case f g (in₀ t) ≡ f t
    case₁   : {B : Set} (f g : ⊤ → B) (t : ⊤) → case f g (in₁ t) ≡ g t
    only    : {B : Set} (f g : ⊤ → B) (h : Carrier → B)
            → ((t : ⊤) → h (in₀ t) ≡ f t) → ((t : ⊤) → h (in₁ t) ≡ g t) → (c : Carrier) → h c ≡ case f g c
open TwoLabels

PreservesLabels : (P Q : TwoLabels) → (Carrier P → Carrier Q) → Set
PreservesLabels P Q f = ((t : ⊤) → f (in₀ P t) ≡ in₀ Q t) × ((t : ⊤) → f (in₁ P t) ≡ in₁ Q t)

two-labels : Canonical TwoLabels Carrier
two-labels = record
  { Preserves    = PreservesLabels
  ; preserves-id = λ P → (λ _ → refl) , (λ _ → refl)
  ; preserves-∘  = λ P Q R {f} {g} p q →
      (λ t → trans (cong g (fst p t)) (fst q t)) , (λ t → trans (cong g (snd p t)) (snd q t))
  ; compare      = λ P Q → case P (in₀ Q) (in₁ Q)
  ; preserved    = λ P Q → case₀ P (in₀ Q) (in₁ Q) , case₁ P (in₀ Q) (in₁ Q)
  ; unique       = λ P Q {f} {g} p q x →
      trans (only P (in₀ Q) (in₁ Q) f (fst p) (snd p) x) (sym (only P (in₀ Q) (in₁ Q) g (fst q) (snd q) x))
  }

sides : TwoLabels
sides = record
  { Carrier = Side ; in₀ = λ _ → left ; in₁ = λ _ → right
  ; case = λ f g s → pickSide s (f tt) (g tt) ; case₀ = λ _ _ _ → refl ; case₁ = λ _ _ _ → refl
  ; only = λ { f g h p q left → p tt ; f g h p q right → q tt } }

codes : TwoLabels
codes = record
  { Carrier = Code ; in₀ = λ _ → c0 ; in₁ = λ _ → c1
  ; case = λ f g c → pickCode c (f tt) (g tt) ; case₀ = λ _ _ _ → refl ; case₁ = λ _ _ _ → refl
  ; only = λ { f g h p q c0 → p tt ; f g h p q c1 → q tt } }

units : TwoLabels
units = record
  { Carrier = ⊤ ⊎ ⊤ ; in₀ = inl ; in₁ = inr
  ; case = λ { f g (inl t) → f t ; f g (inr t) → g t } ; case₀ = λ _ _ _ → refl ; case₁ = λ _ _ _ → refl
  ; only = λ { f g h p q (inl t) → p t ; f g h p q (inr t) → q t } }

open Canonical two-labels public using () renaming
  (compare to relabel; justify to relabel-justify; composite to relabel-composite; round-trip to relabel-round-trip;
   comparison to relabelling)

-- The explicit map preserves the labels, by `refl`; so it is the derived one.
straight-derived : (s : Side) → straightTo s ≡ relabel sides codes s
straight-derived = relabel-justify sides codes straightTo ((λ _ → refl) , (λ _ → refl))

-- The two descriptions of the right map agree: the law for all results, and the two labels.
keeps→labels : (f : Side → Code) → KeepsMap f → PreservesLabels sides codes f
keeps→labels f law = (λ _ → keeps→straight f law left) , (λ _ → keeps→straight f law right)

labels→keeps : (f : Side → Code) → PreservesLabels sides codes f → KeepsMap f
labels→keeps f p = straight→keeps f (λ s → trans (relabel-justify sides codes f p s) (sym (straight-derived s)))

------------------------------------------------------------------------
-- The second client: Booleans and bits. Only the two instances are new.

data Bit : Set where
  b0 b1 : Bit

booleans bits : TwoLabels
booleans = record
  { Carrier = Bool ; in₀ = λ _ → false ; in₁ = λ _ → true
  ; case = λ { f g false → f tt ; f g true → g tt } ; case₀ = λ _ _ _ → refl ; case₁ = λ _ _ _ → refl
  ; only = λ { f g h p q false → p tt ; f g h p q true → q tt } }
bits = record
  { Carrier = Bit ; in₀ = λ _ → b0 ; in₁ = λ _ → b1
  ; case = λ { f g b0 → f tt ; f g b1 → g tt } ; case₀ = λ _ _ _ → refl ; case₁ = λ _ _ _ → refl
  ; only = λ { f g h p q b0 → p tt ; f g h p q b1 → q tt } }

bit : Bool → Bit
bit = relabel booleans bits

activeLow : Bool → Bit
activeLow false = b1
activeLow true  = b0

not : Bool → Bool
not false = true
not true  = false

flip : Bit → Bit
flip b0 = b1
flip b1 = b0

KeepsComplement : (Bool → Bit) → Set
KeepsComplement f = (b : Bool) → f (not b) ≡ flip (f b)

bit-complement : KeepsComplement bit
bit-complement false = refl
bit-complement true  = refl

activeLow-complement : KeepsComplement activeLow
activeLow-complement false = refl
activeLow-complement true  = refl

-- Complement alone leaves exactly these two maps, and they differ.
two-remain : (f : Bool → Bit) → KeepsComplement f → ((b : Bool) → f b ≡ bit b) ⊎ ((b : Bool) → f b ≡ activeLow b)
two-remain f law = from-false (f false) refl
  where
  from-false : (b : Bit) → f false ≡ b → ((b : Bool) → f b ≡ bit b) ⊎ ((b : Bool) → f b ≡ activeLow b)
  from-false b0 p = inl λ { false → p ; true → trans (law false) (cong flip p) }
  from-false b1 p = inr λ { false → p ; true → trans (law false) (cong flip p) }

they-differ : ((b : Bool) → bit b ≡ activeLow b) → ⊥
they-differ same with same false
... | ()

-- One label settles it.
one-label : (f : Bool → Bit) → KeepsComplement f → f false ≡ b0 → (b : Bool) → f b ≡ bit b
one-label f law at-false false = at-false
one-label f law at-false true  = trans (law false) (cong flip at-false)
