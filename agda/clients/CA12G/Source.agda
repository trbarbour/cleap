{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12G, part 1. What a match on a pair means in the source, in a local
-- extension of the language: `matchᴾ e b` takes the pair `e` apart and goes on with
-- `b`, which has two new variables. The FIRST field is bound first, so in `b` the
-- first field is `there here` and the second is `here`. No tree, supply or generated
-- program is mentioned here.
module CA12G.Source where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers
open import Meaning.Approximation
open import Meaning.Decisions

infix 5 _of-pair_
record Matchᴾ (Γ : Ctx) (τ : Ty) : Set where
  constructor _of-pair_
  field
    scrutinee : Exp Γ (nat ⊗ nat)
    body      : Exp (Γ ▸ nat ▸ nat) τ
open Matchᴾ public

------------------------------------------------------------------------
-- The rule

-- The body's variables, when the pair has been evaluated as far as `v`.
opened : {Γ : Ctx} → Env Γ → Part (nat ⊗ nat) → Env (Γ ▸ nat ▸ nat)
opened ρ v = (ρ , firstOr ⊥ᵖ v) , secondOr ⊥ᵖ v

-- `ρ ⊢ m ⇓ᴾ (Δ , r)`: `m` yields `r` and demands `Δ` of the variables. It is the rule
-- for `bindᵉ` with two differences.
--   * The scrutinee is judged by `⇓` and not by `⇓?`: it is never left out.
--   * Its part `v` has to be a constructed pair, whose fields are what the body
--     demands. A body that reads neither field demands `pairᵖ ⊥ᵖ ⊥ᵖ`, not `none`.
-- The pair is evaluated once, and each field at most once. The body's own rules join
-- its uses of a field, as they do for any variable.
infix 3 _⊢_⇓ᴾ_ _⊢_⇓ᴾ?_
_⊢_⇓ᴾ_ _⊢_⇓ᴾ?_ : {Γ : Ctx} {τ : Ty} → Env Γ → Matchᴾ Γ τ → Yield Γ τ → Set
_⊢_⇓ᴾ_ {Γ} {τ} ρ (e of-pair b) y =
  Σ (Yield Γ (nat ⊗ nat)) λ { (Δ , v) → (ρ ⊢ e ⇓ (Δ , v)) ×
  Σ (Yield (Γ ▸ nat ▸ nat) τ) λ { (((Θ , p) , q) , r) → (opened ρ v ⊢ b ⇓ (((Θ , p) , q) , r)) ×
  ((pairᵖ p q ≡ v) × ((join Γ Δ Θ , r) ≡ y)) } }

-- Where the match itself isn't demanded, nothing of it is evaluated.
_⊢_⇓ᴾ?_ {Γ} {τ} ρ m y = ((unused Γ , nothingOf τ) ≡ y) ⊎ (ρ ⊢ m ⇓ᴾ y)

infix 3 _yieldsᴾ_
_yieldsᴾ_ : {τ : Ty} → Matchᴾ ∅ τ → Val τ → Set
_yieldsᴾ_ {τ} m v = tt ⊢ m ⇓ᴾ (tt , whole τ v)

------------------------------------------------------------------------
-- The bag of derivations, by the same rule

⟦_⟧ᴾ : {Γ : Ctx} {τ : Ty} → Matchᴾ Γ τ → Env Γ → List (Yield Γ τ)
⟦_⟧ᴾ {Γ} (e of-pair b) ρ = each (⟦ e ⟧ ρ) λ { (Δ , v) → each (⟦ b ⟧ (opened ρ v)) λ { (((Θ , p) , q) , r) →
  keep (_≟ᵖ_ {nat ⊗ nat} (pairᵖ p q) v) (join Γ Δ Θ , r) } }

derivationsᴾ : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) (ρ : Env Γ) (y : Yield Γ τ) → y ∈ ⟦ m ⟧ᴾ ρ ≅ (ρ ⊢ m ⇓ᴾ y)
derivationsᴾ (e of-pair b) ρ y = ∈-each (⟦ e ⟧ ρ) _ ∘≅ Σ≅ λ { (Δ , v) → ×≅ (derivations e ρ _)
  (∈-each (⟦ b ⟧ (opened ρ v)) _ ∘≅ Σ≅ λ { (((Θ , p) , q) , r) → ×≅ (derivations b (opened ρ v) _)
  (∈-keep (_≟ᵖ_ {nat ⊗ nat} (pairᵖ p q) v) (unique (_≟ᵖ_ {nat ⊗ nat}))) }) }

------------------------------------------------------------------------
-- The scrutinee is always demanded, at least to its constructor

constructor-demanded : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y)
                     → AtMost (nat ⊗ nat) (pairᵖ ⊥ᵖ ⊥ᵖ) (snd (fst d))
constructor-demanded m (_ , _ , _ , _ , refl , _) = tt , tt

-- So a match on what has no derivation has none.
strict : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} → ((v : Yield Γ (nat ⊗ nat)) → ρ ⊢ scrutinee m ⇓ v → ⊥)
       → {y : Yield Γ τ} → ρ ⊢ m ⇓ᴾ y → ⊥
strict m n (v , d , _) = n v d

------------------------------------------------------------------------
-- It demands no more than there is, and something is demanded of it

match-some : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ m ⇓ᴾ y → Some τ (snd y)
match-some (_ of-pair b) (_ , _ , _ , k , _ , refl) = yields-some b k

match-below : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ m ⇓ᴾ y → AtMostᴱ Γ (fst y) ρ
match-below {Γ} (e of-pair b) {ρ} (_ , d , _ , k , _ , refl) = joinᴱ-least Γ _ _ ρ (demand-below e d) (fst (fst (demand-below b k)))

------------------------------------------------------------------------
-- Nothing administrative is counted: a derivation is its choices, as it is for the
-- other constructs (`Meaning.Decisions.unique-derivation`)

Sameᴾ : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} → ρ ⊢ m ⇓ᴾ y → θ ⊢ m ⇓ᴾ z → Set
Sameᴾ (e of-pair b) (_ , d , _ , k , _) (_ , c , _ , l , _) = Same e d c × Same b k l

private
  All : {A : Set} → (A → Set) → Set
  All {A} P = Σ A P

  opened-fits : {Γ : Ctx} (ρ θ : Env Γ) (v w : Part (nat ⊗ nat)) → Fitsᴱ Γ ρ θ → Fits (nat ⊗ nat) v w → Fitsᴱ (Γ ▸ nat ▸ nat) (opened ρ v) (opened θ w)
  opened-fits ρ θ none        w           f g = (f , tt) , tt
  opened-fits ρ θ (pairᵖ a b) none        f g = (f , fits-⊥ a) , fits-⊥ b
  opened-fits ρ θ (pairᵖ a b) (pairᵖ c d) f (g , h) = (f , g) , h

  fields : {Γ : Ctx} → Env (Γ ▸ nat ▸ nat) → Part (nat ⊗ nat)
  fields ((_ , p) , q) = pairᵖ p q

match-demand-once : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) (c : θ ⊢ m ⇓ᴾ z)
                  → Fitsᴱ Γ ρ θ → Sameᴾ m d c → snd y ≡ snd z → fst y ≡ fst z
match-demand-once {Γ} (e of-pair b) {ρ} {θ} ((_ , v) , d , _ , k , u , refl) ((_ , w) , c , _ , l , x , refl) f (s , t) q =
  both-yes (join Γ) (demand-once e d c f s (trans (sym u) (trans (cong fields inside) x))) (cong (λ y → fst (fst y)) inside)
  where inside = demand-once b k l (opened-fits ρ θ v w f (yields-fit e d c f s)) t q

private
  match-once : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) (c : ρ ⊢ m ⇓ᴾ z)
             → Sameᴾ m d c → snd y ≡ snd z → _≡_ {A = All (ρ ⊢ m ⇓ᴾ_)} (y , d) (z , c)
  match-once {Γ} {τ} (e of-pair b) {ρ} ((_ , v) , d , _ , k , u , refl) ((_ , w) , c , _ , l , x , refl) (s , t) q =
    go (_ , d) (_ , c) (once e d c s v≡w) k l u x t q
    where
    v≡w : v ≡ w
    v≡w = trans (sym u) (trans (cong fields (demand-once b k l
      (opened-fits ρ ρ v w (fitsᴱ-refl Γ ρ) (yields-fit e d c (fitsᴱ-refl Γ ρ) s)) t q)) x)
    -- The scrutinee's derivations are equal, and then the body's are.
    go : (d c : All (ρ ⊢ e ⇓_)) → d ≡ c → {y z : Yield (Γ ▸ nat ▸ nat) τ}
       → (k : opened ρ (snd (fst d)) ⊢ b ⇓ y) (l : opened ρ (snd (fst c)) ⊢ b ⇓ z)
       → (u : fields (fst y) ≡ snd (fst d)) (x : fields (fst z) ≡ snd (fst c)) → Same b k l → snd y ≡ snd z
       → _≡_ {A = All (ρ ⊢ e of-pair b ⇓ᴾ_)} (_ , fst d , snd d , _ , k , u , refl) (_ , fst c , snd c , _ , l , x , refl)
    go d .d refl {y} {z} k l u x t q = inner (y , k) (z , l) (once b k l t q) u x
      where
      inner : (k l : All (opened ρ (snd (fst d)) ⊢ b ⇓_)) → k ≡ l → (u : fields (fst (fst k)) ≡ snd (fst d)) (x : fields (fst (fst l)) ≡ snd (fst d))
            → _≡_ {A = All (ρ ⊢ e of-pair b ⇓ᴾ_)} (_ , fst d , snd d , _ , snd k , u , refl) (_ , fst d , snd d , _ , snd l , x , refl)
      inner k .k refl u x = cong (λ u → _ , fst d , snd d , _ , snd k , u , refl) (unique (_≟ᵖ_ {nat ⊗ nat}) u x)

  at-one : {A : Set} {P : A → Set} → Discrete A → {a : A} (p q : P a) → _≡_ {A = All P} (a , p) (a , q) → p ≡ q
  at-one {A} {P} _≟_ {a} p q e = trans (sym (cong (λ r → subst P r p) (unique _≟_ (cong fst e) refl))) (over (a , p) (a , q) e)
    where
    over : (u v : All P) (e : u ≡ v) → subst P (cong fst e) (snd u) ≡ snd v
    over u .u refl = refl

unique-match : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d c : ρ ⊢ m ⇓ᴾ y) → Sameᴾ m d c → d ≡ c
unique-match {Γ} {τ} m d c s = at-one (yield-eq {Γ} {τ}) d c (match-once m d c s refl)
