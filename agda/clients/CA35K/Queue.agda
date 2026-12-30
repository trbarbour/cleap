{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K: the queue. The triples come from groups of four members, and groups that overlap have triples in common. So
-- the same triple can come several times, with its members in any order. `once` keeps the first question for each set of
-- members, by CA34K's key.

module CA35K.Queue where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (same)
open import CA30R.Ledger using (Ledger)
open import CA30R.Spend using (Question ; triple)
open import CA33F.Tail using (Asked ; plain ; question ; every)
open import CA34H.Cliques using (Four ; four)
open import CA34K.Key
open import CA34K.Once using (Each ; Different ; each-map)
open import CA34K.Right using (SameKey)

private variable
  n : Nat

triples-of : List (Four n) → List (Question n)
triples-of []                  = []
triples-of (four a b c e ∷ fs) = triple a b c ∷ triple a b e ∷ triple a c e ∷ triple b c e ∷ triples-of fs

------------------------------------------------------------------------
-- 1. Without repetitions

same-names? : List (Var n) → List (Var n) → Bool
same-names? []       []       = true
same-names? []       (_ ∷ _)  = false
same-names? (_ ∷ _)  []       = false
same-names? (a ∷ as) (b ∷ bs) = choose (same a b) (same-names? as bs) false

-- The questions with other members than these
without : List (Var n) → List (Question n) → List (Question n)
without k []       = []
without k (q ∷ qs) = choose (same-names? k (key q)) (without k qs) (q ∷ without k qs)

once : List (Question n) → List (Question n)
once []       = []
once (q ∷ qs) = q ∷ without (key q) (once qs)

------------------------------------------------------------------------
-- 2. No two of them have the same members, and none is missing.

private
  same-self : (a : Var n) → same a a ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr a) = same-self a

  same-names : (a b : Var n) → same a b ≡ true → a ≡ b
  same-names {suc n} (inl _) (inl _) e = refl
  same-names {suc n} (inl _) (inr _) ()
  same-names {suc n} (inr _) (inl _) ()
  same-names {suc n} (inr a) (inr b) e = cong inr (same-names a b e)

  names-self : (as : List (Var n)) → same-names? as as ≡ true
  names-self []       = refl
  names-self (a ∷ as) = trans (cong (λ b → choose b (same-names? as as) false) (same-self a)) (names-self as)

  names-equal : (as bs : List (Var n)) → same-names? as bs ≡ true → as ≡ bs
  names-equal []       []       e = refl
  names-equal []       (_ ∷ _)  ()
  names-equal (_ ∷ _)  []       ()
  names-equal (a ∷ as) (b ∷ bs) e = by (same a b) refl e
    where
    pairwise : {a b : Var _} {as bs : List (Var _)} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
    pairwise refl refl = refl
    by : (d : Bool) → same a b ≡ d → choose d (same-names? as bs) false ≡ true → a ∷ as ≡ b ∷ bs
    by true  s f = pairwise (same-names a b s) (names-equal as bs f)
    by false s ()

  differ : true ≡ false → ⊥
  differ ()

  Other : List (Var n) → Question n → Set
  Other k q = key q ≡ k → ⊥

  without-other : (k : List (Var n)) (qs : List (Question n)) → Each (Other k) (without k qs)
  without-other k []       = tt
  without-other k (q ∷ qs) = by (same-names? k (key q)) refl
    where
    by : (b : Bool) → same-names? k (key q) ≡ b → Each (Other k) (choose b (without k qs) (q ∷ without k qs))
    by true  _ = without-other k qs
    by false s = (λ e → differ (trans (sym (names-self k)) (trans (cong (same-names? k) (sym e)) s))) , without-other k qs

  without-each : {P : Question n → Set} (k : List (Var n)) (qs : List (Question n)) → Each P qs → Each P (without k qs)
  without-each         k []       _        = tt
  without-each {P = P} k (q ∷ qs) (p , ps) = by (same-names? k (key q))
    where
    by : (b : Bool) → Each P (choose b (without k qs) (q ∷ without k qs))
    by true  = without-each k qs ps
    by false = p , without-each k qs ps

  Unlike : List (Question n) → Set
  Unlike = Different (λ q p → key q ≡ key p)

  without-unlike : (k : List (Var n)) (qs : List (Question n)) → Unlike qs → Unlike (without k qs)
  without-unlike k []       _        = tt
  without-unlike k (q ∷ qs) (d , ds) = by (same-names? k (key q))
    where
    by : (b : Bool) → Unlike (choose b (without k qs) (q ∷ without k qs))
    by true  = without-unlike k qs ds
    by false = without-each k qs d , without-unlike k qs ds

once-unlike : (qs : List (Question n)) → Different (λ q p → key q ≡ key p) (once qs)
once-unlike []       = tt
once-unlike (q ∷ qs) = without-other (key q) (once qs) , without-unlike (key q) (once qs) (once-unlike qs)

-- One with the same members is in the list.
Kept : Question n → List (Question n) → Set
Kept q []       = ⊥
Kept q (p ∷ ps) = (key q ≡ key p) ⊎ Kept q ps

private
  still-kept : (k : List (Var n)) (q : Question n) (ps : List (Question n)) → Kept q ps → (key q ≡ k) ⊎ Kept q (without k ps)
  still-kept k q (p ∷ ps) h = by (same-names? k (key p)) refl h
    where
    by : (b : Bool) → same-names? k (key p) ≡ b → (key q ≡ key p) ⊎ Kept q ps → (key q ≡ k) ⊎ Kept q (choose b (without k ps) (p ∷ without k ps))
    by true  s (inl e) = inl (trans e (sym (names-equal k (key p) s)))
    by true  _ (inr h) = still-kept k q ps h
    by false _ (inl e) = inr (inl e)
    by false _ (inr h) = later (still-kept k q ps h)
      where
      later : (key q ≡ k) ⊎ Kept q (without k ps) → (key q ≡ k) ⊎ Kept q (p ∷ without k ps)
      later (inl e) = inl e
      later (inr h) = inr (inr h)

once-keeps : (qs : List (Question n)) (q : Question n) → q ∈ qs → Kept q (once qs)
once-keeps (p ∷ qs) q (inl e) = inl (cong key (sym e))
once-keeps (p ∷ qs) q (inr m) = still-kept (key p) q (once qs) (once-keeps qs q m)
