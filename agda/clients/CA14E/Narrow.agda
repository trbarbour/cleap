{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14E, part 2. The narrowing obligation. `Meaning.Narrow` proves of every present
-- construct that a derivation depends only on what it demands. If the match on a pair
-- became a construct of `Exp`, it would owe that clause too. `Obligation` states it. It
-- is met here for the match and for binders above it, from the clauses of the parts.
module CA14E.Narrow where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers using (firstOr; secondOr)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow
open import CA12G.Source
open import CA14E.Scope

-- For a judgement `Way ρ y` and the relation "make the same choices": a derivation holds
-- in every environment that has what it demands, and it makes the same choices there.
record Obligation (Γ : Ctx) (τ : Ty) (Way : Env Γ → Yield Γ τ → Set)
  (Alike : {ρ θ : Env Γ} {y z : Yield Γ τ} → Way ρ y → Way θ z → Set) : Set where
  field
    moved : {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → Way ρ y → Way θ y
    alike : {ρ θ η : Env Γ} {y z : Yield Γ τ} (b : AtMostᴱ Γ (fst y) θ) (d : Way ρ y) (c : Way η z) → Alike d c → Alike (moved θ b d) c

private
  both-in : (Γ : Ctx) (Δ Θ ρ θ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → AtMostᴱ Γ (join Γ Δ Θ) θ → AtMostᴱ Γ Δ θ × AtMostᴱ Γ Θ θ
  both-in Γ Δ Θ ρ θ x y j = atMostᴱ-trans Γ Δ _ θ (joinᴱ-left Γ Δ Θ ρ x y) j , atMostᴱ-trans Γ Θ _ θ (joinᴱ-right Γ Δ Θ ρ x y) j

  via : (Γ : Ctx) {A : Set} (f : A → Env Γ) {a b : A} (θ : Env Γ) → a ≡ b → AtMostᴱ Γ (f b) θ → AtMostᴱ Γ (f a) θ
  via Γ f θ e = subst (λ a → AtMostᴱ Γ (f a) θ) (sym e)

  parts-in : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → (d : ρ ⊢ m ⇓ᴾ y)
           → AtMostᴱ Γ (fst (fst d)) θ × AtMostᴱ (Γ ▸ nat ▸ nat) (fst (fst (snd (snd d)))) (opened θ (snd (fst d)))
  parts-in {Γ} (e of-pair b) {ρ} θ i (_ , d , _ , k , _ , x) =
    let (r , p) , q = demand-below b k ; f , g = both-in Γ _ _ ρ θ (demand-below e d) r (via Γ fst θ x i) in f , ((g , p) , q)

  binder-in : {Γ : Ctx} {σ τ : Ty} (e : Exp Γ σ) (s : Scoped (Γ ▸ σ) τ) {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → (d : ρ ⊢ binding e s ⇓ˢ y)
            → AtMostᴱ Γ (fst (fst d)) θ × AtMostᴱ (Γ ▸ σ) (fst (fst (snd (snd d)))) (θ , snd (fst d))
  binder-in {Γ} e s {ρ} θ i (_ , d , _ , k , _ , x) =
    let r , p = below-scoped s k ; f , g = both-in Γ _ _ ρ θ (demand-below? e d) r (via Γ fst θ x i) in f , (g , p)

narrowᴾ : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → ρ ⊢ m ⇓ᴾ y → θ ⊢ m ⇓ᴾ y
narrowᴾ m@(e of-pair b) θ i d@(v , d₁ , w , k , u , x) =
  v , narrow e θ (fst (parts-in m θ i d)) d₁ , w , narrow b (opened θ (snd v)) (snd (parts-in m θ i d)) k , u , x

narrowˢ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → ρ ⊢ s ⇓ˢ y → θ ⊢ s ⇓ˢ y
narrowˢ (matching m)  θ i d = narrowᴾ m θ i d
narrowˢ (binding e s) θ i d@(v , d₁ , w , k , u , x) =
  v , narrow? e θ (fst (binder-in e s θ i d)) d₁ , w , narrowˢ s (θ , snd v) (snd (binder-in e s θ i d)) k , u , x

narrowᴾ-same : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) {ρ θ η : Env Γ} {y z : Yield Γ τ} (i : AtMostᴱ Γ (fst y) θ) (d : ρ ⊢ m ⇓ᴾ y) (c : η ⊢ m ⇓ᴾ z)
             → Sameᴾ m d c → Sameᴾ m (narrowᴾ m θ i d) c
narrowᴾ-same (e of-pair b) i (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrow-same e _ d c s , narrow-same b _ k l t

narrowˢ-same : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ θ η : Env Γ} {y z : Yield Γ τ} (i : AtMostᴱ Γ (fst y) θ) (d : ρ ⊢ s ⇓ˢ y) (c : η ⊢ s ⇓ˢ z)
             → Sameˢ s d c → Sameˢ s (narrowˢ s θ i d) c
narrowˢ-same (matching m)  i d c s = narrowᴾ-same m i d c s
narrowˢ-same (binding e b) i (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrow-same? e _ d c s , narrowˢ-same b _ k l t

for-the-match : {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) → Obligation Γ τ (_⊢ m ⇓ᴾ_) (Sameᴾ m)
for-the-match m = record { moved = narrowᴾ m ; alike = narrowᴾ-same m }

for-the-scope : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) → Obligation Γ τ (_⊢ s ⇓ˢ_) (Sameˢ s)
for-the-scope s = record { moved = narrowˢ s ; alike = narrowˢ-same s }

same-reflˢ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y) → Sameˢ s d d
same-reflˢ (matching (e of-pair b)) (_ , d , _ , k , _) = same-refl e d , same-refl b k
same-reflˢ (binding e s) (_ , d , _ , k , _) = same?-refl e d , same-reflˢ s k

-- So the derivations with one demand are the same in all environments that hold it.
narrowˢ≅ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ θ : Env Γ} {y : Yield Γ τ} → AtMostᴱ Γ (fst y) ρ → AtMostᴱ Γ (fst y) θ → (ρ ⊢ s ⇓ˢ y) ≅ (θ ⊢ s ⇓ˢ y)
narrowˢ≅ s {ρ} {θ} b b′ = iso (narrowˢ s θ b′) (narrowˢ s ρ b) (back b b′) (back b′ b)
  where
  back : {ρ θ : Env _} {y : Yield _ _} (b : AtMostᴱ _ (fst y) ρ) (b′ : AtMostᴱ _ (fst y) θ) (d : ρ ⊢ s ⇓ˢ y) → narrowˢ s ρ b (narrowˢ s θ b′ d) ≡ d
  back b b′ d = unique-scoped s _ d (narrowˢ-same s b (narrowˢ s _ b′ d) d (narrowˢ-same s b′ d d (same-reflˢ s d)))
