{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11E, the price of a source derivation, through ONE translation that is the
-- same at every fuel. The reader is that of CA8's certificate.
module CA11E.Source where

open import Kics.Base
open import Kics.Bag using (to)
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Search.Certificate using (Translation; source; certificate)
open import CA10E.Budgets using (Provider; renamed; read)
open import CA10E.Fuel using (searched)
open import CA11E.Price

module Through {τ : Ty} {e : Exp ∅ τ} (t : Tree (Val τ)) (s : Translation {τ} e t) where

  sourced : Provider (_yields_ {τ} e)
  sourced = renamed (searched [] t) (λ v → flip≅ (s v))

  source-price : (v : Val τ) → _yields_ {τ} e v → Nat
  source-price v d = price [] t (to (s v) d)

  source-priced : Priced sourced source-price
  source-priced = renamed-priced (λ v → flip≅ (s v)) (searched-priced [] t)

  same-reader : (f : Nat) {v : Val τ} (m : v ∈ answers (search f [] t)) → read sourced f m ≡ source (certificate {e = e} t s f) m
  same-reader f m = refl

  -- A derivation of the source is behind a position at fuel f exactly when its price is at most f.
  found→paid : (f : Nat) {v : Val τ} (d : _yields_ {τ} e v) → Σ (v ∈ answers (search f [] t)) (λ m → source (certificate {e = e} t s f) m ≡ d) → source-price v d ≤ f
  found→paid = returned→paid source-priced

  paid→found : (f : Nat) {v : Val τ} (d : _yields_ {τ} e v) → source-price v d ≤ f → Σ (v ∈ answers (search f [] t)) λ m → source (certificate {e = e} t s f) m ≡ d
  paid→found = buys source-priced
