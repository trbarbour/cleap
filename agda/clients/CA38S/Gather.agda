{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38S, evidence in parts. CA38F's stream gives certificates, and CA38E's book keeps them. What is kept between two turns is the book and how
-- many certificates were looked at.
--
-- * Two parts are the same as one (`in-parts`).
-- * A five has one entry, however often it comes (`Apart (keys …)` in `CA38S.Right`). To look at the same certificates again changes no total
--   (`seen-again`), for example if a caller has lost its place.
module CA38S.Gather where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; _≤ᵇ_ ; +-assoc)
open import CA13H.Language using (Val ; Var)
open import CA30R.Ledger using (larger)
open import CA35D.Right using (All-in)
open import CA37F.Anchor using (Found ; keep)
open import CA38E.Evidence
open import CA38E.Right using (equal-is ; equal-itself ; nothing-new)
open import CA38F.Stream using (leave)

private variable
  A : Set
  n : Nat

entries-of : List (Found n) → List (Entry n)
entries-of []       = []
entries-of (f ∷ fs) = entry f ∷ entries-of fs

record Gathered (n : Nat) : Set where
  constructor gathered
  field
    seen : Nat           -- how many certificates were looked at
    book : Book n
open Gathered public

nothing-yet : Gathered n
nothing-yet = gathered 0 []

gather : Nat → List (Found n) → Gathered n → Gathered n
gather b fs (gathered p old) = gathered (p + b) (take-in (entries-of (keep b (leave p fs))) old)

------------------------------------------------------------------------
-- 1. Parts

private
  leave-twice : (p b : Nat) (as : List A) → leave (p + b) as ≡ leave b (leave p as)
  leave-twice zero    b       as       = refl
  leave-twice (suc p) zero    []       = refl
  leave-twice (suc p) (suc b) []       = refl
  leave-twice (suc p) b       (_ ∷ as) = leave-twice p b as

  one-book : (b c : Nat) (fs : List (Found n)) (old : Book n) →
             take-in (entries-of (keep c (leave b fs))) (take-in (entries-of (keep b fs)) old) ≡ take-in (entries-of (keep (b + c) fs)) old
  one-book zero    c       fs       old = refl
  one-book (suc b) zero    []       old = refl
  one-book (suc b) (suc c) []       old = refl
  one-book (suc b) c       (f ∷ fs) old = one-book b c fs (note (entry f) old)

  pair : {p q : Nat} {b c : Book n} → p ≡ q → b ≡ c → gathered p b ≡ gathered q c
  pair refl refl = refl

in-parts : (b c : Nat) (fs : List (Found n)) (G : Gathered n) → gather c fs (gather b fs G) ≡ gather (b + c) fs G
in-parts b c fs (gathered p old) = pair (+-assoc p b c)
  (trans (cong (λ gs → take-in (entries-of (keep c gs)) (take-in (entries-of (keep b (leave p fs))) old)) (leave-twice p b fs)) (one-book b c (leave p fs) old))

------------------------------------------------------------------------
-- 2. Again

private
  no : true ≡ false → ⊥
  no ()

  choosing : {B : Set} (P : B → Set) (b : Bool) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  choosing P true  f g = f refl
  choosing P false f g = g refl

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = choosing (a ≤_) (a ≤ᵇ b) (is-below a b) (λ _ → ≤-refl a)
    where
    is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
    is-below zero    b       _ = tt
    is-below (suc a) zero    ()
    is-below (suc a) (suc b) e = is-below a b e

  larger-right : (a b : Nat) → b ≤ larger a b
  larger-right a b = choosing (b ≤_) (a ≤ᵇ b) (λ _ → ≤-refl b) (is-above a b)
    where
    is-above : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
    is-above zero    b       ()
    is-above (suc a) zero    _ = tt
    is-above (suc a) (suc b) e = is-above a b e

  said-new : (S : Val n) (e : Nat) (b : Book n) → e ≤ said S (note (S , e) b)
  said-new S e []            = subst (λ c → e ≤ choose c e 0) (sym (equal-itself S)) (≤-refl e)
  said-new S e ((T , f) ∷ b) = choosing (λ b → e ≤ said S b) (equal S T) {(T , larger f e) ∷ b} {(T , f) ∷ note (S , e) b}
    (λ h → subst (λ c → e ≤ choose c (larger f e) (said S b)) (sym h) (larger-right f e))
    (λ h → subst (λ c → e ≤ choose c f (said S (note (S , e) b))) (sym h) (said-new S e b))

  said-more : (S : Val n) (x : Entry n) (b : Book n) → said S b ≤ said S (note x b)
  said-more S x       []            = tt
  said-more S (T , e) ((R , f) ∷ b) = choosing (λ b′ → said S ((R , f) ∷ b) ≤ said S b′) (equal T R) {(R , larger f e) ∷ b} {(R , f) ∷ note (T , e) b}
    (λ _ → at-first (equal S R) (≤-refl (said S b)) (larger-left f e)) (λ _ → at-first (equal S R) (said-more S (T , e) b) (≤-refl f))
    where
    at-first : (c : Bool) {x y u v : Nat} → x ≤ y → u ≤ v → choose c u x ≤ choose c v y
    at-first true  p q = q
    at-first false p q = p

  In-book : Book n → Entry n → Set
  In-book b (S , e) = e ≤ said S b

  looser : (x : Entry n) (b : Book n) (es : List (Entry n)) → All-in (In-book b) es → All-in (In-book (note x b)) es
  looser x b []             _        = tt
  looser x b ((S , e) ∷ es) (h , hs) = ≤-trans e (said S b) (said S (note x b)) h (said-more S x b) , looser x b es hs

  after-all : (es ds : List (Entry n)) (b : Book n) → All-in (In-book b) ds → All-in (In-book (take-in es b)) ds
  after-all []       ds b h = h
  after-all (e ∷ es) ds b h = after-all es ds (note e b) (looser e b ds h)

  all-in-book : (es : List (Entry n)) (b : Book n) → All-in (In-book (take-in es b)) es
  all-in-book []             b = tt
  all-in-book ((S , e) ∷ es) b = fst (after-all es ((S , e) ∷ []) (note (S , e) b) (said-new S e b , tt)) , all-in-book es (note (S , e) b)

  nothing-from : (i : Var n) (es : List (Entry n)) (b : Book n) → All-in (In-book b) es → pivot i (take-in es b) ≡ pivot i b
  nothing-from i []             b _        = refl
  nothing-from i ((S , e) ∷ es) b (h , hs) = trans (nothing-from i es (note (S , e) b) (looser (S , e) b es hs)) (nothing-new i S e b h)

-- Whatever came in between
seen-again : (i : Var n) (es others : List (Entry n)) (b : Book n) → let now = take-in others (take-in es b) in pivot i (take-in es now) ≡ pivot i now
seen-again i es others b = nothing-from i es (take-in others (take-in es b)) (after-all others es (take-in es b) (all-in-book es b))
