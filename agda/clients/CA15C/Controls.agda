{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C, closed cases with expected answers written by hand.
module CA15C.Controls where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; cong)
open import CA13H.Language
open import CA13H.Store using () renaming (Store to Aged)
import CA13H.Controls as H
open import CA15C.Signature
open import CA15C.Client hiding (yes; no)
open import CA15C.Finite using (size; Once; one-proof)
open import CA15C.Booleans
open import CA15C.Aged
open import CA15C.Owing
import CA15C.Table

tabled : Domain Atoms
tabled = CA15C.Table.table Atom Sat sat?
tabled-complete : Complete Atoms tabled
tabled-complete = CA15C.Table.table-complete Atom Sat sat?

tabled-or : Domain WithOr
tabled-or = CA15C.Table.table Wider WiderSat wider?

-- `x` is older than `y`. Under a private unknown, which is `inl tt`, they are `x′` and `y′`.
x y : Var 2
x = inr (inl tt)
y = inl tt
x′ y′ p : Var 3
x′ = inr x
y′ = inr y
p  = inl tt

pattern pair a b = (tt , a) , b

told′ : {n : Nat} → List (Atom n) → Script Atoms n
told′ []       = done
told′ (c ∷ cs) = told c (told′ cs)

-- The four questions about two visible bits, in the order FF, FT, TF, TT
Four : Set
Four = (Answer × Answer) × (Answer × Answer)

four : (D : Domain Atoms) → Script Atoms 2 → Four
four D s = (at false false , at false true) , (at true false , at true true)
  where
  at : Bool → Bool → Answer
  at a b = possible Atoms D 2 s (told′ (x is a ∷ y is b ∷ []))

-- And about one of them
single : (D : Domain Atoms) → Script Atoms 2 → Var 2 → Answer × Answer
single D s v = at false , at true
  where
  at : Bool → Answer
  at b = possible Atoms D 2 s (told′ (v is b ∷ []))

private
  Y N U : Answer
  Y = Answer.yes
  N = Answer.no
  U = unknown

------------------------------------------------------------------------
-- 1. Two unknowns tied to each other through a private one. When it is hidden, the tie
-- stays. The single answers are the same for both scripts.

tied opposed : Script Atoms 2
tied    = some (told′ (p ≐ x′ ∷ p ≐ y′ ∷ [])) done
opposed = some (told′ (p ≐ x′ ∷ p ≢ y′ ∷ [])) done

tied-four : (four aged tied ≡ ((Y , N) , (N , Y))) × (four tabled tied ≡ ((Y , N) , (N , Y)))
tied-four = refl , refl
opposed-four : (four aged opposed ≡ ((N , Y) , (Y , N))) × (four tabled opposed ≡ ((N , Y) , (Y , N)))
opposed-four = refl , refl

singles : (D : Domain Atoms) → Set
singles D = (single D tied x ≡ (Y , Y)) × (single D tied y ≡ (Y , Y)) × (single D opposed x ≡ (Y , Y)) × (single D opposed y ≡ (Y , Y))
singles-same : singles aged × singles tabled
singles-same = (refl , refl , refl , refl) , (refl , refl , refl , refl)

-- For every script and question, and not only for these
always : (n : Nat) (s q : Script Atoms n) → possible Atoms aged n s q ≡ possible Atoms tabled n s q
always = same-answer Atoms aged tabled aged-complete tabled-complete

-- 2. An alias, written both ways
reversed : (four aged (told′ (x ≐ y ∷ [])) ≡ four aged (told′ (y ≐ x ∷ []))) × (four tabled (told′ (x ≐ y ∷ [])) ≡ four tabled (told′ (y ≐ x ∷ [])))
         × (four aged (told′ (y ≐ x ∷ [])) ≡ ((Y , N) , (N , Y)))
reversed = refl , refl , refl

-- 3. A contradiction inside the private part
clash : (four aged (some (told′ (p ≐ x′ ∷ p ≢ x′ ∷ [])) done) ≡ ((N , N) , (N , N))) × (four tabled (some (told′ (p ≐ x′ ∷ p ≢ x′ ∷ [])) done) ≡ ((N , N) , (N , N)))
clash = refl , refl

------------------------------------------------------------------------
-- 4. A solver that stops. Two scripts with the same first two constraints: both are
-- undecided at budget 2, and the complete solvers say yes to one and no to the other.

fine broken : Script Atoms 2
fine   = told′ (x ≐ y ∷ x is true ∷ y is true  ∷ [])
broken = told′ (x ≐ y ∷ x is true ∷ y is false ∷ [])

ask : Domain Atoms → Script Atoms 2 → Answer
ask D s = possible Atoms D 2 s done

both-stop : (ask (owing 2) fine ≡ U) × (ask (owing 2) broken ≡ U)
both-stop = refl , refl
opposite-ends : (ask aged fine ≡ Y) × (ask aged broken ≡ N) × (ask tabled fine ≡ Y) × (ask tabled broken ≡ N)
opposite-ends = refl , refl , refl , refl
-- What was owed wasn't lost.
later-decided : (ask (owing 3) fine ≡ Y) × (ask (owing 3) broken ≡ N)
later-decided = refl , refl

-- So completeness isn't a consequence of the laws.
owing-incomplete : Complete Atoms (owing 2) → ⊥
owing-incomplete c = c 2 (run Atoms (owing 2) 2 (Domain.start (owing 2) 2) fine)

------------------------------------------------------------------------
-- 5. The witness is the solver's own. A client that shows it can tell two solvers apart.

shown : (D : Domain Atoms) → List (Val 2)
shown D = from (Domain.check D 2 (Domain.start D 2))
  where
  from : {P : Val 2 → Set} → Verdict P → List (Val 2)
  from (confirmed ρ _) = ρ ∷ []
  from _               = []

other-witness : (shown aged ≡ pair false false ∷ []) × (shown tabled ≡ pair true true ∷ [])
other-witness = refl , refl

------------------------------------------------------------------------
-- 6. The table after hiding: two members, on four rows. Its length counts the hidden
-- bit as well. The laws allow this, and so the length isn't the number.

halved : List (Val 1)
halved = Domain.hide tabled 1 (Domain.start tabled 2)

four-rows : size halved ≡ 4
four-rows = refl

each-bit : List (Val 1)
each-bit = (tt , false) ∷ (tt , true) ∷ []

length-is-no-count : Counts Atoms tabled 1 halved (size halved) → ⊥
length-is-no-count c = two (one-number Atoms tabled 1 halved (each-bit , members , once , refl) c)
  where
  two : 2 ≡ 4 → ⊥
  two ()
  members : (ρ : Val 1) → (ρ ∈ each-bit) ⇔ (ρ ∈ halved)
  members (tt , false) = (λ _ → inr (inr (inl refl))) , λ _ → inl refl
  members (tt , true)  = (λ _ → inl refl) , λ _ → inr (inl refl)
  apart : {ρ : Val 1} → (tt , false) ≡ ρ → (tt , true) ≡ ρ → ⊥
  apart refl ()
  once : Once each-bit
  once ρ = at
    where
    at : (p q : ((tt , false) ≡ ρ) ⊎ ((tt , true) ≡ ρ) ⊎ ⊥) → p ≡ q
    at (inl e)       (inl f)       = cong inl (one-proof 1 e f)
    at (inr (inl e)) (inr (inl f)) = cong (λ e → inr (inl e)) (one-proof 1 e f)
    at (inl e)       (inr (inl f)) = ⊥-elim (apart e f)
    at (inr (inl e)) (inl f)       = ⊥-elim (apart f e)
    at (inl _)       (inr (inr ()))
    at (inr (inl _)) (inr (inr ()))
    at (inr (inr ())) _

-- The store of CA13H counts it right: one open entry.
aged-two : fst (aged-counts 1 (Domain.hide aged 1 (Domain.start aged 2))) ≡ 2
aged-two = refl

------------------------------------------------------------------------
-- 7. Entailment, by the general construction and by the table's own

says : {P : Set} → Dec P → Bool
says (yes _) = true
says (no _)  = false

follows : (says (aged-entails 2 (just H.equal) (y ≐ x)) ≡ true) × (says (aged-entails 2 (just H.equal) (x is true)) ≡ false)
follows = refl , refl
tabled-follows : (says (CA15C.Table.table-entails Atom Sat sat? 2 (pair true true ∷ pair false false ∷ []) (y ≐ x)) ≡ true)
               × (says (CA15C.Table.table-entails Atom Sat sat? 2 (pair true true ∷ pair false false ∷ []) (x is true)) ≡ false)
tabled-follows = refl , refl

------------------------------------------------------------------------
-- 8. The limit. With `x or y` in the language the table still is a solver, with three
-- rows. No store of CA13H can stand for them, so none can obey `tell-law`.

three : Domain.tell tabled-or 2 (Domain.start tabled-or 2) (x or-is y) ≡ pair true true ∷ pair true false ∷ pair false true ∷ []
three = refl

no-aged-or : (tell : Maybe (Aged 2) → Wider 2 → Maybe (Aged 2))
           → ((σ : Maybe (Aged 2)) (c : Wider 2) (ρ : Val 2) → Held 2 ρ (tell σ c) ⇔ (Held 2 ρ σ × WiderSat 2 ρ c)) → ⊥
no-aged-or tell law = by (tell all (x or-is y)) (law all (x or-is y))
  where
  all = Domain.start aged 2
  to-or : (ρ : Val 2) → WiderSat 2 ρ (x or-is y) → H.Or ρ
  to-or (pair false b) (inl ())
  to-or (pair false b) (inr e) = e
  to-or (pair true b)  _       = tt
  from-or : (ρ : Val 2) → H.Or ρ → WiderSat 2 ρ (x or-is y)
  from-or (pair false b) e = inr e
  from-or (pair true b)  _ = inl refl
  by : (r : Maybe (Aged 2)) → ((ρ : Val 2) → Held 2 ρ r ⇔ (Held 2 ρ all × WiderSat 2 ρ (x or-is y))) → ⊥
  by nothing  l = snd (l (pair true true)) (Domain.start-in aged 2 (pair true true) , inl refl)
  by (just σ) l = H.no-store-for-or σ λ ρ → (λ i → to-or ρ (snd (fst (l ρ) i))) , λ o → snd (l ρ) (Domain.start-in aged 2 ρ , from-or ρ o)
