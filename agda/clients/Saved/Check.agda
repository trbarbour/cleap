{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, the check number. A text is read as a number to the base 11, one place
-- for each symbol, modulo 97. The last number of a text is chosen so that the whole text
-- gives 1 (`closed`). So one rule covers every symbol, also those of the check number.
--
-- PROVED: if two texts that give the same differ in one symbol only, or in two neighbours
-- that changed places, they don't differ at all (`one-changed`, `two-exchanged`). This is
-- against accidents. Whoever wants to can make a text that gives 1.
module Saved.Check where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.Nat using (_==_; _*_; _-_; _<_; mod-helper)
open import Kics.Runtime using (_≤_)
open import CA22B.Text using (Symbol; end; code; symbol; write; same-number; itself; both-true)
open Symbol

rest-97 : Nat → Nat
rest-97 n = mod-helper 0 96 n 96

step : Nat → Symbol → Nat
step h c = rest-97 (h * 11 + code c)

run : Nat → List Symbol → Nat
run h []       = h
run h (c ∷ cs) = run (step h c) cs

-- The least number that makes it 1. One below 229 always does.
closing : Nat → Nat
closing h = from 229 0
  where
  from : (fuel c : Nat) → Nat
  from zero       c = c
  from (suc fuel) c = by (run h (write (c ∷ [])) == 1)
    where
    by : Bool → Nat
    by true  = c
    by false = from fuel (suc c)

closed : List Symbol → List Symbol
closed body = body ++ write (closing (run 0 body) ∷ [])

------------------------------------------------------------------------
-- Finite tables, checked by computing

private
  below : Nat → (Nat → Bool) → Bool
  below zero    P = true
  below (suc n) P = P n && below n P

  below-all : (n : Nat) (P : Nat → Bool) → below n P ≡ true → (k : Nat) → suc k ≤ n → P k ≡ true
  below-all zero    P e k ()
  below-all (suc n) P e k p = by (compared k n p)
    where
    compared : (k n : Nat) → suc k ≤ suc n → (k ≡ n) ⊎ (suc k ≤ n)
    compared zero    zero    p = inl refl
    compared zero    (suc n) p = inr tt
    compared (suc k) (suc n) p = up (compared k n p)
      where
      up : (k ≡ n) ⊎ (suc k ≤ n) → (suc k ≡ suc n) ⊎ (suc k ≤ n)
      up (inl e) = inl (cong suc e)
      up (inr q) = inr q
    by : (k ≡ n) ⊎ (suc k ≤ n) → P k ≡ true
    by (inl i) = trans (cong P i) (fst (both-true e))
    by (inr q) = below-all n P (snd (both-true e)) k q

  of-code : (c : Symbol) → symbol (code c) ≡ c
  of-code d0  = refl
  of-code d1  = refl
  of-code d2  = refl
  of-code d3  = refl
  of-code d4  = refl
  of-code d5  = refl
  of-code d6  = refl
  of-code d7  = refl
  of-code d8  = refl
  of-code d9  = refl
  of-code end = refl

  code-one : (c d : Symbol) → code c ≡ code d → c ≡ d
  code-one c d e = trans (sym (of-code c)) (trans (cong symbol e) (of-code d))

  code-small : (c : Symbol) → suc (code c) ≤ 11
  code-small d0  = tt
  code-small d1  = tt
  code-small d2  = tt
  code-small d3  = tt
  code-small d4  = tt
  code-small d5  = tt
  code-small d6  = tt
  code-small d7  = tt
  code-small d8  = tt
  code-small d9  = tt
  code-small end = tt

  each : (Symbol → Bool) → Bool
  each P = below 11 λ k → P (symbol k)

  each-all : (P : Symbol → Bool) → each P ≡ true → (c : Symbol) → P c ≡ true
  each-all P e c = trans (cong P (sym (of-code c))) (below-all 11 (λ k → P (symbol k)) e (code c) (code-small c))

  less-is : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  less-is zero    (suc b) e = tt
  less-is (suc a) (suc b) e = less-is a b e

  -- 53 · 11 is 1 modulo 97. So what comes after a symbol fixes what was before it, and
  -- the two together fix the symbol.
  before which : Nat → Nat → Nat
  before c r = rest-97 ((r + 97 - c) * 53)
  which h r = rest-97 (r + 1067 - h * 11)

  row : Nat → Symbol → Bool
  row h c = (step h c < 97) && ((before (code c) (step h c) == h) && (code (symbol (which h (step h c))) == code c))

  table : Nat → Bool
  table h = each (row h)

  implied : Bool → Bool → Bool
  implied true  b = b
  implied false _ = true

  implied-is : (a b c d : Nat) → implied (a == b) (c == d) ≡ true → a ≡ b → c ≡ d
  implied-is a b c d e i = same-number c d (subst (λ t → implied t (c == d) ≡ true) (trans (cong (a ==_) (sym i)) (itself a)) e)

  pair : Nat → Symbol → Symbol → Bool
  pair h a b = implied (step (step h a) b == step (step h b) a) (code a == code b)

  exchanged : Nat → Bool
  exchanged h = each λ a → each (pair h a)

  closes : Nat → Bool
  closes h = run h (write (closing h ∷ [])) == 1

  opaque
    table-holds : below 97 table ≡ true
    table-holds = refl

    exchanged-holds : below 97 exchanged ≡ true
    exchanged-holds = refl

    closing-holds : below 97 closes ≡ true
    closing-holds = refl

------------------------------------------------------------------------
-- What follows for all texts

  Small : Nat → Set
  Small h = suc h ≤ 97

  three : (a b c : Bool) → (a && (b && c)) ≡ true → (a ≡ true) × ((b ≡ true) × (c ≡ true))
  three true true true e = refl , (refl , refl)

  entry : (h : Nat) (c : Symbol) → Small h → ((step h c < 97) ≡ true) × (((before (code c) (step h c) == h) ≡ true) × ((code (symbol (which h (step h c))) == code c) ≡ true))
  entry h c p = three (step h c < 97) (before (code c) (step h c) == h) (code (symbol (which h (step h c))) == code c) (each-all (row h) (below-all 97 table table-holds h p) c)

  step-small : (h : Nat) (c : Symbol) → Small h → Small (step h c)
  step-small h c p = less-is (step h c) 97 (fst (entry h c p))

  step-before : (h h′ : Nat) (c : Symbol) → Small h → Small h′ → step h c ≡ step h′ c → h ≡ h′
  step-before h h′ c p p′ e = trans (sym (is h p)) (trans (cong (before (code c)) e) (is h′ p′))
    where
    is : (h : Nat) → Small h → before (code c) (step h c) ≡ h
    is h p = same-number (before (code c) (step h c)) h (fst (snd (entry h c p)))

  step-symbol : (h : Nat) (c d : Symbol) → Small h → step h c ≡ step h d → c ≡ d
  step-symbol h c d p e = code-one c d (trans (sym (is c)) (trans (cong (λ r → code (symbol (which h r))) e) (is d)))
    where
    is : (c : Symbol) → code (symbol (which h (step h c))) ≡ code c
    is c = same-number (code (symbol (which h (step h c)))) (code c) (snd (snd (entry h c p)))

  run-small : (h : Nat) (cs : List Symbol) → Small h → Small (run h cs)
  run-small h []       p = p
  run-small h (c ∷ cs) p = run-small (step h c) cs (step-small h c p)

  run-before : (h h′ : Nat) (cs : List Symbol) → Small h → Small h′ → run h cs ≡ run h′ cs → h ≡ h′
  run-before h h′ []       p p′ e = e
  run-before h h′ (c ∷ cs) p p′ e = step-before h h′ c p p′ (run-before (step h c) (step h′ c) cs (step-small h c p) (step-small h′ c p′) e)

run-++ : (h : Nat) (cs ds : List Symbol) → run h (cs ++ ds) ≡ run (run h cs) ds
run-++ h []       ds = refl
run-++ h (c ∷ cs) ds = run-++ (step h c) cs ds

closed-is-1 : (body : List Symbol) → run 0 (closed body) ≡ 1
closed-is-1 body = trans (run-++ 0 body (write (closing (run 0 body) ∷ []))) (same-number (run (run 0 body) (write (closing (run 0 body) ∷ []))) 1 (below-all 97 closes closing-holds (run 0 body) (run-small 0 body tt)))

one-changed : (cs ds : List Symbol) (c d : Symbol) → run 0 (cs ++ c ∷ ds) ≡ run 0 (cs ++ d ∷ ds) → c ≡ d
one-changed cs ds c d e = step-symbol h c d small (run-before (step h c) (step h d) ds (step-small h c small) (step-small h d small) (trans (sym (run-++ 0 cs (c ∷ ds))) (trans e (run-++ 0 cs (d ∷ ds)))))
  where
  h = run 0 cs
  small = run-small 0 cs tt

two-exchanged : (cs ds : List Symbol) (c d : Symbol) → run 0 (cs ++ c ∷ d ∷ ds) ≡ run 0 (cs ++ d ∷ c ∷ ds) → c ≡ d
two-exchanged cs ds c d e = code-one c d (implied-is (step (step h c) d) (step (step h d) c) (code c) (code d) (each-all (pair h c) (each-all (λ a → each (pair h a)) (below-all 97 exchanged exchanged-holds h small) c) d) ends)
  where
  h = run 0 cs
  small = run-small 0 cs tt
  ends : step (step h c) d ≡ step (step h d) c
  ends = run-before (step (step h c) d) (step (step h d) c) ds (step-small (step h c) d (step-small h c small)) (step-small (step h d) c (step-small h d small)) (trans (sym (run-++ 0 cs (c ∷ d ∷ ds))) (trans e (run-++ 0 cs (d ∷ c ∷ ds))))
