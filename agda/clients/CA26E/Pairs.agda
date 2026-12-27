{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26E, the conditions that CA19B had until 27 December 2026: a position whose key
-- was decided gets that bit, and EVERY pair of positions with one key gets an equality. They are
-- kept here as what the links are compared with.
module CA26E.Pairs where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions ; decided ; sameID)
open import CA14C.Program
open import CA15A.Solve using (by-store)
open import CA18D.Word hiding (known)
open import CA19B.Told using (later-term ; later ; first ; satisfies-++)

------------------------------------------------------------------------
-- The conditions

told-bit : {n : Nat} → Maybe Bool → Guards (suc n)
told-bit nothing  = []
told-bit (just c) = bit c ≐ first ∷ []

told-bits : (n : Nat) → Decisions → Keys n → Guards n
told-bits zero    δ _        = []
told-bits (suc n) δ (i , is) = told-bit (decided i δ) ++ map later (told-bits n δ is)

-- The positions that have the key `i` are equal to the term `t`.
told-if : {n : Nat} → Bool → Atom n → Guards n
told-if true  c = c ∷ []
told-if false c = []

-- `at` finds a position of the rest in the whole row.
told-same : (n : Nat) {m : Nat} → ID → Term m → (Var n → Var m) → Keys n → Guards m
told-same zero    i t at _        = []
told-same (suc n) i t at (j , js) = told-if (sameID j i) (t ≐ var (at (inl tt))) ++ told-same n i t (λ x → at (inr x)) js

told-aliases : (n : Nat) → Keys n → Guards n
told-aliases zero    _        = []
told-aliases (suc n) (i , is) = told-same n i first inr is ++ map later (told-aliases n is)

told : (n : Nat) → Decisions → Keys n → Guards n
told n δ ks = told-bits n δ ks ++ told-aliases n ks

solved-by-pairs : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
solved-by-pairs n δ ks gs = by-store n (told n δ ks ++ gs)

------------------------------------------------------------------------
-- They hold of a row exactly if it is consistent

private
  two : (f : Bool → Bool → Bool) {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  &&-true : (a : Bool) → (a && true) ≡ a
  &&-true true  = refl
  &&-true false = refl

  later-value : (n : Nat) (b : Bool) (ρ : Bits n) (t : Term n) → value (suc n) (b , ρ) (later-term t) ≡ value n ρ t
  later-value n b ρ (bit c) = refl
  later-value n b ρ (var x) = refl

  later-check : (n : Nat) (b : Bool) (ρ : Bits n) (g : Atom n) → check (suc n) (b , ρ) (later g) ≡ check n ρ g
  later-check n b ρ (s ≐ t) = two same-bit (later-value n b ρ s) (later-value n b ρ t)
  later-check n b ρ (s ≠ t) = two (λ a c → same-bit a (flip c)) (later-value n b ρ s) (later-value n b ρ t)

  later-right : (n : Nat) (b : Bool) (gs : Guards n) (ρ : Bits n) → satisfies (suc n) (map later gs) (b , ρ) ≡ satisfies n gs ρ
  later-right n b []       ρ = refl
  later-right n b (g ∷ gs) ρ = two _&&_ (later-check n b ρ g) (later-right n b gs ρ)

  bits-right : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (told-bits n δ ks) ρ ≡ presets n δ ks ρ
  bits-right zero    δ _        _       = refl
  bits-right (suc n) δ (i , is) (b , ρ) = trans (satisfies-++ (suc n) (told-bit (decided i δ)) _ (b , ρ))
    (two _&&_ (here (decided i δ)) (trans (later-right n b (told-bits n δ is) ρ) (bits-right n δ is ρ)))
    where
    here : (m : Maybe Bool) → satisfies (suc n) (told-bit m) (b , ρ) ≡ preset m b
    here nothing  = refl
    here (just c) = &&-true (same-bit c b)

  same-right : (n : Nat) {m : Nat} (i : ID) (t : Term m) (at : Var n → Var m) (js : Keys n) (ω : Bits m) (ρ : Bits n)
             → ((x : Var n) → look m ω (at x) ≡ look n ρ x) → satisfies m (told-same n i t at js) ω ≡ alias n i (value m ω t) js ρ
  same-right zero        i t at _        ω _       e = refl
  same-right (suc n) {m} i t at (j , js) ω (c , ρ) e = trans (satisfies-++ m (told-if (sameID j i) _) _ ω)
    (two _&&_ (here (sameID j i)) (same-right n i t (λ x → at (inr x)) js ω ρ (λ x → e (inr x))))
    where
    here : (s : Bool) → satisfies m (told-if s (t ≐ var (at (inl tt)))) ω ≡ same s (value m ω t) c
    here true  = trans (&&-true _) (cong (same-bit (value m ω t)) (e (inl tt)))
    here false = refl

  aliases-right : (n : Nat) (ks : Keys n) (ρ : Bits n) → satisfies n (told-aliases n ks) ρ ≡ aliases n ks ρ
  aliases-right zero    _        _       = refl
  aliases-right (suc n) (i , is) (b , ρ) = trans (satisfies-++ (suc n) (told-same n i first inr is) _ (b , ρ))
    (two _&&_ (same-right n i first inr is (b , ρ) ρ (λ _ → refl)) (trans (later-right n b (told-aliases n is) ρ) (aliases-right n is ρ)))

told-right : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (told n δ ks) ρ ≡ consistent n δ ks ρ
told-right n δ ks ρ = trans (satisfies-++ n (told-bits n δ ks) _ ρ) (two _&&_ (bits-right n δ ks ρ) (aliases-right n ks ρ))
