{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22J, what has to reach the third search. Decisions on keys that no continuation reads
-- may be dropped. Nothing else may: for each other key there is a continuation that notices, and
-- there is one for every unit of fuel.
module CA22J.Threaded where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import Link.States using (sameID-true)
open import CA13I.Keys using (keys ; Agree ; Covers ; known ; same-search)
open import CA20L.Product using (known-key)
open import CA22J.Continue

private variable
  A B C : Set

------------------------------------------------------------------------
-- Enough: the decisions on the keys that are read

only  : List ID → Decisions → Decisions
onlyB : Bool → ID × Bool → Decisions → Decisions
only ks []            = []
only ks ((i , b) ∷ δ) = onlyB (known i ks) (i , b) (only ks δ)
onlyB true  d δ = d ∷ δ
onlyB false d δ = δ

private
  not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
  not-both refl ()

  decided-step : (i j : ID) (b : Bool) {δ ε : Decisions} → decided i δ ≡ decided i ε → decided i ((j , b) ∷ δ) ≡ decided i ((j , b) ∷ ε)
  decided-step i j b e with sameID i j
  ... | true  = refl
  ... | false = e

  decided-past : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i ((j , b) ∷ δ) ≡ decided i δ
  decided-past i j b δ no with sameID i j in e
  ... | true  = ⊥-elim (no (sameID-true i j e))
  ... | false = refl

  only-same : (ks : List ID) (i : ID) → known i ks ≡ true → (δ : Decisions) → decided i δ ≡ decided i (only ks δ)
  only-same ks i m []            = refl
  only-same ks i m ((j , b) ∷ δ) = by (known j ks) refl
    where
    by : (c : Bool) → known j ks ≡ c → decided i ((j , b) ∷ δ) ≡ decided i (onlyB c (j , b) (only ks δ))
    by true  e = decided-step i j b (only-same ks i m δ)
    by false e = trans (decided-past i j b δ (λ { refl → not-both m e })) (only-same ks i m δ)

only-agrees : (ks : List ID) (δ : Decisions) → Agree ks δ (only ks δ)
only-agrees ks δ = go ks (λ i m → known-key i ks m)
  where
  go : (js : List ID) → ((i : ID) → i ∈ js → known i ks ≡ true) → Agree js δ (only ks δ)
  go []       h = tt
  go (j ∷ js) h = only-same ks j (h j (inl refl)) δ , go js (λ i m → h i (inr m))

narrowed : List ID → Client A B C → Client A B C
narrowed ks go m ε a b = go m (only ks ε) a b

-- If the list covers every continuation, the narrowed client is as good, inside the product too.
narrowed-runs : (ks : List ID) (go : Client A B C) (k : A × B → Tree C) → ((v : A × B) → Covers ks (k v)) → Runs go k → Runs (narrowed ks go) k
narrowed-runs ks go k covers runs m ε a b = trans (runs m (only ks ε) a b) (sym (same-search m (k (a , b)) (covers (a , b) (only-agrees ks ε))))

------------------------------------------------------------------------
-- Needed: every decision on a key that is read. The continuation asks for this key.

asks : ID → Tree Bool
asks i = choice i (ret false) (ret true)

decision-needed : (i : ID) (δ ε : Decisions) → search 0 δ (asks i) ≡ search 0 ε (asks i) → decided i δ ≡ decided i ε
decision-needed i δ ε e = trans (sym (heard (decided i δ))) (trans (cong back e) (heard (decided i ε)))
  where
  back : Outcome Bool → Maybe Bool
  back (outcome [] _)      = nothing
  back (outcome (b ∷ _) _) = just b
  heard : (d : Maybe Bool) {δ : Decisions} → back (searchC d 0 δ i (ret false) (ret true)) ≡ d
  heard (just false) = refl
  heard (just true)  = refl
  heard nothing      = refl

------------------------------------------------------------------------
-- Needed: the fuel, neither more nor less. The continuation makes `m` choices on new keys.

ones : Nat → ID
ones zero    = []
ones (suc j) = true ∷ ones j

length-of : List Bool → Nat
length-of []       = 0
length-of (_ ∷ xs) = suc (length-of xs)

-- Every decision is on a key shorter than `j`.
Shorter : Nat → Decisions → Set
Shorter j []            = ⊤
Shorter j ((i , _) ∷ δ) = (suc (length-of i) ≤ j) × Shorter j δ

deep : Nat → Nat → Tree Nat
deep zero    j = ret 0
deep (suc m) j = choice (ones j) fail (deep m (suc j))

private
  longer : (i : ID) (j : Nat) → suc (length-of i) ≤ j → sameID (ones j) i ≡ false
  longer []          (suc j) p = refl
  longer (true ∷ i)  (suc j) p = longer i j p
  longer (false ∷ i) (suc j) p = refl

  new-key : (j : Nat) (δ : Decisions) → Shorter j δ → decided (ones j) δ ≡ nothing
  new-key j []            s       = refl
  new-key j ((i , b) ∷ δ) (p , s) with sameID (ones j) i | longer i j p
  ... | false | _ = new-key j δ s

  one-longer : (j : Nat) (δ : Decisions) → Shorter j δ → Shorter (suc j) δ
  one-longer j []            s       = tt
  one-longer j ((i , b) ∷ δ) (p , s) = ≤-suc (suc (length-of i)) j p , one-longer j δ s

  length-ones : (j : Nat) → suc (length-of (ones j)) ≤ suc j
  length-ones zero    = tt
  length-ones (suc j) = length-ones j

  pays : Nat → Nat → Status
  pays g       zero    = exhausted
  pays zero    (suc m) = cut
  pays (suc g) (suc m) = pays g m

  paid : (g m j : Nat) (δ : Decisions) → Shorter j δ → status (search g δ (deep m j)) ≡ pays g m
  paid g       zero    j δ s = refl
  paid zero    (suc m) j δ s = cong (λ d → status (searchC d 0 δ (ones j) fail (deep m (suc j)))) (new-key j δ s)
  paid (suc g) (suc m) j δ s = trans (cong (λ d → status (searchC d (suc g) δ (ones j) fail (deep m (suc j)))) (new-key j δ s))
    (paid g m (suc j) ((ones j , true) ∷ δ) (length-ones j , one-longer j δ s))

  same-fuel : (g h : Nat) → ((m : Nat) → pays g m ≡ pays h m) → g ≡ h
  same-fuel zero    zero    e = refl
  same-fuel zero    (suc h) e with e 1
  ... | ()
  same-fuel (suc g) zero    e with e 1
  ... | ()
  same-fuel (suc g) (suc h) e = cong suc (same-fuel g h (λ m → e (suc m)))

fuel-needed : (g h j : Nat) (δ ε : Decisions) → Shorter j δ → Shorter j ε → ((m : Nat) → search g δ (deep m j) ≡ search h ε (deep m j)) → g ≡ h
fuel-needed g h j δ ε s s′ e = same-fuel g h (λ m → trans (sym (paid g m j δ s)) (trans (cong status (e m)) (paid h m j ε s′)))
