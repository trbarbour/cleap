{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: from the listed draws to the names of answers, and the agreement with the tree.
-- `agrees` is for any program with two draws up to numerals whose tree is one of CA32B's
-- problems. The places in it come from the list, and nothing here is about one program.
module CA34B.Agree where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Link.Translate using (Region; below; Apart; _∋_)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using () renaming (next to next-of-upTo)
open import CA11H.Direct using (when)
open import CA31A.Stock using (Answer; yes; no)
open import CA32A.Loops using (verdict; _fits_; each≡)
open import CA32B.Prices using (Price; value; problem)
open import CA33B.Draws using (Draw; rest; paths)
open import CA33B.Loops using (pairs-in; longest; by-loops)
open import CA33B.Search using (searched; result-of)
open import CA33Q.Names hiding (place; bound)
open import CA34B.Sites

------------------------------------------------------------------------
-- 1. The name of "is it v?" in a listed draw up to m: go through its questions

name-from : (Supply → Supply) → (Supply → Maybe ID) → Supply → (m v : Nat) → Maybe ID
name-from next key s zero    v = nothing
name-from next key s (suc m) v = by (v ≟ suc m)
  where
  by : Dec (v ≡ suc m) → Maybe ID
  by (yes _) = key s
  by (no _)  = name-from next key (next s) m v

name-in : Site → (m v : Nat) → Maybe ID
name-in σ = name-from (next σ) (key σ) (place σ)

add-name : Maybe ID → Answer → Decisions → Decisions
add-name nothing  a δ = δ
add-name (just i) a δ = (i , as-bool a) ∷ δ

-- The names of a list of answers, from the two listed draws
translate : Site → Site → (b c : Nat) → List Said → Decisions
translate σ τ b c []                   = []
translate σ τ b c (said short v a ∷ l) = add-name (name-in σ b v) a (translate σ τ b c l)
translate σ τ b c (said long v a ∷ l)  = add-name (name-in τ c v) a (translate σ τ b c l)

------------------------------------------------------------------------
-- 2. What a search returns after some answers. No name, place or supply is in it.

after-answers : List Said → (t b c fuel : Nat) (price : Nat → Nat) → Outcome (Nat × Nat)
after-answers l t b c fuel price = outcome (pairs-in price t dx dy fuel) (verdict (longest dx dy fits fuel))
  where
  dx = left-of (answer-to l short) b
  dy = left-of (answer-to l long) c

------------------------------------------------------------------------
-- 3. A listed draw is an `upTo` with a numeral. For concrete evidence each field is `refl`.

record Up-to (σ : Site) (m : Nat) : Set where
  field
    own-key  : (s : Supply) → key σ s ≡ just s
    own-next : (s : Supply) → next σ s ≡ next-of-upTo s
    numeral  : bound σ ≡ numᴸ m
    whole    : region σ ≡ below (place σ)

private
  same-name : (σ : Site) (n : Nat) → Up-to σ n → (m v : Nat) → name-in σ m v ≡ name (place σ) m v
  same-name σ n u = go (place σ)
    where
    open Up-to u
    go : (s : Supply) (m v : Nat) → name-from (next σ) (key σ) s m v ≡ name s m v
    go s zero    v = refl
    go s (suc m) v with v ≟ suc m
    ... | yes _ = own-key s
    ... | no _  = trans (cong (λ s → name-from (next σ) (key σ) s m v) (own-next s)) (go (next-of-upTo s) m v)

module _ (σ τ : Site) (b c : Nat) (u : Up-to σ b) (w : Up-to τ c) (h : Apart (region σ) (region τ)) where

  far : (i : ID) → Below (place σ) i → Below (place τ) i → ⊥
  far i p q = h i (subst (_∋ i) (sym (Up-to.whole u)) p) (subst (_∋ i) (sym (Up-to.whole w)) q)

  private
    adds : (m m′ : Maybe ID) (a : Answer) (δ δ′ : Decisions) → m ≡ m′ → δ ≡ δ′ → add-name m a δ ≡ with-name (place σ) (place τ) far b c m′ a δ′
    adds nothing  _ a δ _ refl refl = refl
    adds (just i) _ a δ _ refl refl = refl

  -- So the derived names are those of CA33Q's translation, at the derived places.
  same-names : (l : List Said) → translate σ τ b c l ≡ in-names (place σ) (place τ) far b c l
  same-names []                   = refl
  same-names (said short v a ∷ l) = adds _ _ a _ _ (same-name σ b u b v) (same-names l)
  same-names (said long v a ∷ l)  = adds _ _ a _ _ (same-name τ c w c v) (same-names l)

  ----------------------------------------------------------------------
  -- 4. The agreement. `form` says that the tree is one of CA32B's problems over these draws.

  agrees : (l : List Said) (t fuel : Nat) (price : Nat → Nat) (tree : Tree (Nat × Nat)) (s₁ s₂ s₃ : Supply) (M : Price)
         → tree ≡ problem (place σ) (place τ) t b c s₁ s₂ s₃ M → ((y : Nat) → value M y ≡ price y)
         → search fuel (translate σ τ b c l) tree ≡ after-answers l t b c fuel price
  agrees l t fuel price tree s₁ s₂ s₃ M form cost =
    trans (cong (search fuel δ) form)
    (trans (searched (place σ) (place τ) far t b c s₁ s₂ s₃ M fuel δ)
    (trans (cong (λ d → result-of (value M) t d (rest δ (place τ) c) fuel) of-short)
    (trans (cong (λ d → result-of (value M) t (left-of (answer-to l short) b) d fuel) of-long)
    (trans (by-loops (value M) t (left-of (answer-to l short) b) (left-of (answer-to l long) c) fuel)
    (cong (λ xs → outcome xs (verdict (longest (left-of (answer-to l short) b) (left-of (answer-to l long) c) fits fuel))) (same-pairs (left-of (answer-to l short) b) (left-of (answer-to l long) c)))))))
    where
    δ = translate σ τ b c l
    of-short : rest δ (place σ) b ≡ left-of (answer-to l short) b
    of-short = trans (cong (λ δ → rest δ (place σ) b) (same-names l)) (rest-is-left b (place σ) _ (answer-to l short) (found (place σ) (place τ) far b c l short))
    of-long : rest δ (place τ) c ≡ left-of (answer-to l long) c
    of-long = trans (cong (λ δ → rest δ (place τ) c) (same-names l)) (rest-is-left c (place τ) _ (answer-to l long) (found (place σ) (place τ) far b c l long))
    same-pairs : (dx dy : Draw) → pairs-in (value M) t dx dy fuel ≡ pairs-in price t dx dy fuel
    same-pairs dx dy = each≡ (paths dx) λ { (x , p) → each≡ (paths dy) λ { (y , q) → cong (λ z → when ((p + q) fits fuel) (when (t == (x + z)) (one (x , y)))) (cost y) } }
