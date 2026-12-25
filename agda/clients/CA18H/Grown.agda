{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18H: spaces where a row grows by a `Kid`, while clients extend it by an element
-- and `pick` says which kid that adds. The two need not match. Each space has a solver
-- with all of CA15C's laws, a table of rows, so those laws say nothing on the matter.
open import Kics.Base
open import Kics.Bag using (Discrete)
open import CA18H.Lists using (Every)

module CA18H.Grown (Kid : Set) (same : Discrete Kid) (kids : Every Kid) (Elem : Set) (pick : Elem → Kid) where

open import Kics.Bag using (Dec; yes; no; _≅_; to; from; ∈-each; each; keep; sym; cong; subst)
open import CA13H.Language using (_⇔_; Var)
open import CA15C.Signature
open import CA15C.Finite using (Once; size)
open import CA18H.Lists using (_*_; list; all; once; one-once; each-once; keep-out; keep-in)

Row : Nat → Set
Row zero    = ⊤
Row (suc n) = Row n × Kid

entry : (n : Nat) → Row n → Var n → Kid
entry (suc n) (ρ , k) (inl _) = k
entry (suc n) (ρ , k) (inr x) = entry n ρ x

-- A constraint says which kid an unknown has.
space : Space
space = record
  { Cxt = Nat ; Elem = Elem ; Val = Row ; Con = λ n → Var n × Kid
  ; Sat = λ n ρ c → entry n ρ (fst c) ≡ snd c
  ; _▹ = suc ; add = λ n ρ a → ρ , pick a ; restrict = λ n → fst ; restrict-add = λ n ρ a → refl }

row-same : (n : Nat) → Discrete (Row n)
row-same zero    _       _       = yes refl
row-same (suc n) (ρ , a) (ω , b) = both (row-same n ρ ω) (same a b)
  where
  pair : ρ ≡ ω → a ≡ b → (ρ , a) ≡ (ω , b)
  pair refl refl = refl
  both : Dec (ρ ≡ ω) → Dec (a ≡ b) → Dec ((ρ , a) ≡ (ω , b))
  both (yes p) (yes q) = yes (pair p q)
  both (yes _) (no k)  = no λ e → k (cong (λ (r : Row (suc n)) → snd r) e)
  both (no k)  _       = no λ e → k (cong (λ (r : Row (suc n)) → fst r) e)

------------------------------------------------------------------------
-- The solver

Rows : Nat → Set
Rows n = List (Row n)

longer : (n : Nat) → Rows n → Rows (suc n)
longer n xs = each xs λ ρ → each (list kids) λ k → (ρ , k) ∷ []

every : (n : Nat) → Rows n
every zero    = tt ∷ []
every (suc n) = longer n (every n)

pass : (n : Nat) → Rows n → Var n × Kid → Rows n
pass n xs c = each xs λ ρ → keep (same (entry n ρ (fst c)) (snd c)) ρ

shorter : (n : Nat) → Rows (suc n) → Rows n
shorter n xs = each xs λ ω → fst ω ∷ []

private
  longer-law : (n : Nat) (xs : Rows n) (ω : Row (suc n)) → (ω ∈ longer n xs) ⇔ (fst ω ∈ xs)
  longer-law n xs (ρ , k) = (λ m → let _ , i , j = to (∈-each xs _) m ; _ , _ , l = to (∈-each (list kids) _) j in was i l)
                          , λ i → from (∈-each xs _) (ρ , i , from (∈-each (list kids) _) (k , all kids k , inl refl))
    where
    was : {ρ′ : Row n} {k′ : Kid} → ρ′ ∈ xs → (ρ , k) ∈ ((ρ′ , k′) ∷ []) → ρ ∈ xs
    was i (inl e) = subst (_∈ xs) (cong (λ (r : Row (suc n)) → fst r) e) i

  every-in : (n : Nat) (ρ : Row n) → ρ ∈ every n
  every-in zero    _ = inl refl
  every-in (suc n) ω = snd (longer-law n (every n) ω) (every-in n (fst ω))

  pass-law : (n : Nat) (xs : Rows n) (c : Var n × Kid) (ρ : Row n) → (ρ ∈ pass n xs c) ⇔ ((ρ ∈ xs) × (entry n ρ (fst c) ≡ snd c))
  pass-law n xs c ρ = (λ m → let ρ′ , i , j = to (∈-each xs _) m in out i (keep-out (same (entry n ρ′ (fst c)) (snd c)) j))
                    , λ { (i , s) → from (∈-each xs _) (ρ , i , keep-in (same (entry n ρ (fst c)) (snd c)) s refl) }
    where
    out : {ρ′ : Row n} → ρ′ ∈ xs → (entry n ρ′ (fst c) ≡ snd c) × (ρ′ ≡ ρ) → (ρ ∈ xs) × (entry n ρ (fst c) ≡ snd c)
    out i (s , refl) = i , s

  shorter-law : (n : Nat) (xs : Rows (suc n)) (ρ : Row n) → (ρ ∈ shorter n xs) ⇔ Above space n (λ ω → ω ∈ xs) ρ
  shorter-law n xs ρ = (λ m → let ω , i , j = to (∈-each xs _) m in ω , i , head j) , λ { (ω , i , e) → from (∈-each xs _) (ω , i , inl e) }
    where
    head : {ρ′ : Row n} → ρ ∈ (ρ′ ∷ []) → ρ′ ≡ ρ
    head (inl e) = e

  first : (n : Nat) (xs : Rows n) → Verdict (λ ρ → ρ ∈ xs)
  first n []      = refuted λ ρ ()
  first n (ρ ∷ _) = confirmed ρ (inl refl)

solver : Domain space
solver = record
  { Store = Rows ; In = λ n ρ xs → ρ ∈ xs
  ; start = every ; tell = pass ; fresh = longer ; hide = shorter ; check = first
  ; start-in = every-in ; tell-law = pass-law ; fresh-law = longer-law ; hide-law = shorter-law }

------------------------------------------------------------------------
-- The extras do not settle it either: the solver decides, lists, and counts these stores.

complete : Complete space solver
complete n []      = tt
complete n (_ ∷ _) = tt

lists : Listing space solver
lists n xs = xs , λ ρ → (λ m → m) , λ m → m

-- One more kid for each of the kids, counted by the rows and not by `pick`.
open import CA18H.Counting space solver using (Children; factor; fresh-extends)

all-children : (n : Nat) (ρ : Row n) → Children n (λ _ → ⊤) ρ
all-children n ρ = record
  { rows = each (list kids) λ k → (ρ , k) ∷ []
  ; members = λ ω → (λ m → let _ , _ , j = to (∈-each (list kids) _) m in tt , was j)
                  , λ { (_ , refl) → from (∈-each (list kids) _) (snd ω , all kids (snd ω) , inl refl) }
  ; single = each-once (list kids) _ snd (λ k ω → last) (once kids) λ k → one-once (row-same (suc n)) (ρ , k) }
  where
  was : {k : Kid} {ω : Row (suc n)} → ω ∈ ((ρ , k) ∷ []) → fst ω ≡ ρ
  was (inl e) = sym (cong (λ (r : Row (suc n)) → fst r) e)
  last : {k : Kid} {ω : Row (suc n)} → ω ∈ ((ρ , k) ∷ []) → snd ω ≡ k
  last (inl e) = sym (cong (λ (r : Row (suc n)) → snd r) e)

one-empty-row : Counts space solver zero (every zero) 1
one-empty-row = every zero , (λ ρ → (λ m → m) , λ m → m) , one-once (row-same zero) tt , refl

kid-count : Counts space solver 1 (longer zero (every zero)) (1 * size (Children.rows (all-children zero tt)))
kid-count = factor (fresh-extends zero (every zero)) (all-children zero) (λ _ _ → refl) one-empty-row
