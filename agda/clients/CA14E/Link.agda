{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14E, part 3. The translation of a scoped match, and its correspondence with the
-- source. `Trˢ s f A` has CA12G's rule at the match and the rule of `bindᵗ` at each
-- binder. Its premises are unfoldings, regions and translations of the parts. The six
-- facts of `CA12G.Correspond.Means` follow by induction on the binders, and that
-- theorem then gives the correspondence with the final decisions.
module CA14E.Link where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow using (atMostᴱ-trans)
open import Link.Statement using (flip≅)
open import Link.Follow
open import Link.Read
open import Link.Translate hiding (below)
open import Link.Decided
open import Link.OneWay
open import Link.Alike
open import Link.Covers
open import Link.Finds
open import Link.Correct using (Clear; Foreign; whole-some; value-eq)
open import CA9C.Partial using (Least; first; lookup-merge)
open import CA10G.Sequence using (Dependent)
open import CA11G.Match using (Asks; observe-asks; demand-asks)
open import CA11G.Boundary using (Fields; forceᴾ)
open import CA12G.Source
open import CA12G.Correspond
open import CA12G.Pair
open import CA14E.Scope

data Trˢ : {Γ : Ctx} {τ : Ty} → Scoped Γ τ → (Envᴸ Γ → Lifted τ) → Region → Set where
  matchingᵗ : ∀ {Γ τ} {m : Matchᴾ Γ τ} {f A B} → Trᴾ m f A B → Trˢ (matching m) f (A ∪ B)
  bindingᵗ  : ∀ {Γ σ τ} {e : Exp Γ σ} {s : Scoped (Γ ▸ σ) τ} {f g h A B} → ((γ : Envᴸ Γ) → f γ ≡ h (γ , g γ))
            → Tr Γ σ e g A → Trˢ s h B → Apart A B → Trˢ (binding e s) f (A ∪ B)

------------------------------------------------------------------------
-- 1. Operationally: the pair that the match forces, and what it does with the fields.
-- The binders force nothing.

the-pair : ∀ {Γ τ s f A} → Trˢ {Γ} {τ} s f A → Envᴸ Γ → Pairᴸ
the-pair (matchingᵗ t) γ = Trᴾ.g t γ
the-pair (bindingᵗ {g = g} _ _ u _) γ = the-pair u (γ , g γ)

the-arm : ∀ {Γ τ s f A} → Trˢ {Γ} {τ} s f A → Envᴸ Γ → Fields → Lifted τ
the-arm (matchingᵗ t) γ ab = arm (Trᴾ.unfolds t) γ ab
the-arm (bindingᵗ {g = g} _ _ u _) γ ab = the-arm u (γ , g γ) ab

linkˢ : ∀ {Γ τ s f A} (t : Trˢ {Γ} {τ} s f A) {V : Set} {O : Lifted τ → Tree V} → Asks τ O → (γ : Envᴸ Γ)
      → O (f γ) ≡ (forceᴾ (the-pair t γ) >>=ᵀ λ ab → O (the-arm t γ ab))
linkˢ (matchingᵗ t) o γ = link t o γ
linkˢ (bindingᵗ {g = g} c _ u _) {O = O} o γ = trans (cong O (c γ)) (linkˢ u o (γ , g γ))

------------------------------------------------------------------------
-- 2. The decisions of a source derivation: those of what is bound, then of the rest

choicesˢ : ∀ {Γ τ s f A} → Trˢ {Γ} {τ} s f A → {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ s ⇓ˢ y → Decisions
choicesˢ (matchingᵗ t) d = choicesᴾ t d
choicesˢ (bindingᵗ _ t u _) (_ , d , _ , k , _) = choices? t d ++ choicesˢ u k

withinˢ : ∀ {Γ τ s f A} (t : Trˢ {Γ} {τ} s f A) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y) → Within A (choicesˢ t d)
withinˢ (matchingᵗ t) d = Means.inside (meansᴾ t) d
withinˢ (bindingᵗ _ t u _) (_ , d , _ , k , _) i b x with ∈-++⁻ (choices? t d) x
... | inl y = inl (within-region? t d i b y)
... | inr y = inr (withinˢ u k i b y)

-- The use of `apart`: a choice of an outer binder is never one of the match.
one-wayˢ : ∀ {Γ τ s f A} (t : Trˢ {Γ} {τ} s f A) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y) → OneWay (choicesˢ t d)
one-wayˢ (matchingᵗ t) d = Means.single (meansᴾ t) d
one-wayˢ (bindingᵗ _ t u apart) (_ , d , _ , k , _) i b c v w with ∈-++⁻ (choices? t d) v | ∈-++⁻ (choices? t d) w
... | inl v | inl w = one-way? t d i b c v w
... | inr v | inr w = one-wayˢ u k i b c v w
... | inl v | inr w = ⊥-elim (apart i (within-region? t d i b v) (withinˢ u k i c w))
... | inr v | inl w = ⊥-elim (apart i (within-region? t d i c w) (withinˢ u k i b v))

------------------------------------------------------------------------
-- 3. Under one set of decisions: what is derived can be read, and the reverse

coversˢ : ∀ {Γ τ s f A} (t : Trˢ {Γ} {τ} s f A) (ω : Decisions) (γ : Envᴸ Γ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y)
        → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (choicesˢ t d) ω → AtMost τ (snd y) (read τ ω (f γ))
coversˢ (matchingᵗ t) ω γ d a k = Means.readable (meansᴾ t) ω γ d a k
coversˢ (bindingᵗ {g = g} e t u _) ω γ (_ , d , (_ , p) , c , _ , refl) a k = along-≡ ω p (e γ)
  (coversˢ u ω (γ , g γ) c (a , covers? t ω γ d a (kept-first (choices? t d) (choicesˢ u c) ω k)) (kept-second (choices? t d) (choicesˢ u c) ω k))

-- As in Link.Finds, for every environment that holds what is demanded. A binder needs
-- that of the match below it: the variable may have been evaluated further.
Findsˢ : ∀ {Γ τ s f A} → Trˢ {Γ} {τ} s f A → Decisions → Env Γ → Part τ → Set
Findsˢ {Γ} {τ} {s} t ω ρ p = Σ (Env Γ) λ Δ → AtMostᴱ Γ Δ ρ
  × ((θ : Env Γ) → AtMostᴱ Γ Δ θ → Σ (θ ⊢ s ⇓ˢ (Δ , p)) λ d → Kept (choicesˢ t d) ω)

private
  module Two (Γ : Ctx) (Δ Θ ρ : Env Γ) (a : AtMostᴱ Γ Δ ρ) (b : AtMostᴱ Γ Θ ρ) where
    both-in : AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) ρ
    both-in = joinᴱ-least Γ Δ Θ ρ a b
    fst-in : (θ : Env Γ) → AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) θ → AtMostᴱ Γ Δ θ
    fst-in θ = atMostᴱ-trans Γ Δ _ θ (joinᴱ-left Γ Δ Θ ρ a b)
    snd-in : (θ : Env Γ) → AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) θ → AtMostᴱ Γ Θ θ
    snd-in θ = atMostᴱ-trans Γ Θ _ θ (joinᴱ-right Γ Δ Θ ρ a b)

findsˢ : ∀ {Γ τ s f A} (t : Trˢ {Γ} {τ} s f A) (ω : Decisions) (γ : Envᴸ Γ) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (f γ))
       → Findsˢ t ω (readᴱ Γ ω γ) p
findsˢ {Γ} {τ} (matchingᵗ t) ω γ r s a
  with body-derived (Trᴾ.unfolds t) (Trᴾ.bodyᵗ t) ω γ (Trᴾ.g t γ) r s (subst (λ u → AtMost τ r (read τ ω u)) (Trᴾ.calls t γ) a)
... | (p , q) , v , Θ , h′ , d′ with finds (Trᴾ.scrutineeᵗ t) ω γ (pairᵖ p q) tt v
...   | Δ , h , d = _ , both-in , λ θ i →
          let k , l = d θ (fst-in θ i) ; k′ , l′ = d′ θ (snd-in θ i) in
          (_ , k , _ , k′ , refl , refl) , kept-both (choices (Trᴾ.scrutineeᵗ t) k) (choices (Trᴾ.bodyᵗ t) k′) ω l l′
  where open Two Γ Δ Θ (readᴱ Γ ω γ) h h′
findsˢ {Γ} {τ} (bindingᵗ {σ = σ} {g = g} e t u _) ω γ p s a with findsˢ u ω (γ , g γ) p s (subst (λ u → AtMost τ p (read τ ω u)) (e γ) a)
... | (Θ , q) , (h′ , b) , d′ with finds? t ω γ q b
...   | Δ , h , d = _ , both-in , λ θ i →
          let k , l = d θ (fst-in θ i) ; k′ , l′ = d′ (θ , q) (snd-in θ i , atMost-refl σ q) in
          (_ , k , _ , k′ , refl , refl) , kept-both (choices? t k) (choicesˢ u k′) ω l l′
  where open Two Γ Δ Θ (readᴱ Γ ω γ) h h′

kept-sameˢ : ∀ {Γ τ s f A} (t : Trˢ {Γ} {τ} s f A) (ω : Decisions) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y) (c : θ ⊢ s ⇓ˢ z)
           → Kept (choicesˢ t d) ω → Kept (choicesˢ t c) ω → Sameˢ s d c
kept-sameˢ (matchingᵗ t) ω (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
    kept-same e ω d c (kept-first (choices e d) (choices b k) ω f) (kept-first (choices e c) (choices b l) ω g)
  , kept-same b ω k l (kept-second (choices e d) (choices b k) ω f) (kept-second (choices e c) (choices b l) ω g)
  where
  e = Trᴾ.scrutineeᵗ t
  b = Trᴾ.bodyᵗ t
kept-sameˢ (bindingᵗ _ t u _) ω (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
    kept-same? t ω d c (kept-first (choices? t d) (choicesˢ u k) ω f) (kept-first (choices? t c) (choicesˢ u l) ω g)
  , kept-sameˢ u ω k l (kept-second (choices? t d) (choicesˢ u k) ω f) (kept-second (choices? t c) (choicesˢ u l) ω g)

------------------------------------------------------------------------
-- 4. The six facts, and what a client gets

module _ {Γ : Ctx} {τ : Ty} {s : Scoped Γ τ} {f : Envᴸ Γ → Lifted τ} {A : Region} (t : Trˢ s f A) where

  private
    aloneˢ : (ω : Decisions) {Δ Θ : Env Γ} {r : Part τ} (d : Δ ⊢ s ⇓ˢ (Δ , r)) (c : Θ ⊢ s ⇓ˢ (Θ , r)) → Fitsᴱ Γ Δ Θ
           → Kept (choicesˢ t d) ω → Kept (choicesˢ t c) ω → _≡_ {A = Σ (Env Γ) λ Δ → Δ ⊢ s ⇓ˢ (Δ , r)} (Δ , d) (Θ , c)
    aloneˢ ω {r = r} d c f x y = go (demand-onceˢ s d c f same refl) d c same
      where
      same = kept-sameˢ t ω d c x y
      go : {Δ Θ : Env Γ} → Δ ≡ Θ → (d : Δ ⊢ s ⇓ˢ (Δ , r)) (c : Θ ⊢ s ⇓ˢ (Θ , r)) → Sameˢ s d c → _≡_ {A = Σ (Env Γ) λ Δ → Δ ⊢ s ⇓ˢ (Δ , r)} (Δ , d) (Θ , c)
      go refl d c same = cong (_ ,_) (unique-scoped s d c same)

  meansˢ : Means Γ τ f A
  meansˢ = record { Way = λ ρ y → ρ ⊢ s ⇓ˢ y ; own = choicesˢ t ; inside = withinˢ t ; single = one-wayˢ t ; readable = coversˢ t
    ; derived = λ ω γ p x a → let Δ , b , d = findsˢ t ω γ p x a in Δ , b , d Δ (atMostᴱ-refl Γ Δ) ; alone = aloneˢ }

  -- `δ` is what the caller has decided, and `γ` are its values.
  module _ (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear A δ) (foreign : Foreign Γ A γ) where

    module Demandedˢ (r : Part τ) (some : Some τ r) where
      open Correspondence meansˢ δ γ clear foreign r some tt-prop (demand τ (f γ) r) tt (λ ω → reads-demand τ ω (f γ) r) public

      demandedˢ : Derivation δ (demand τ (f γ) r) tt ≅ Answerᴹ
      demandedˢ = answers≅

    module Observedˢ (v : Val τ) where
      open Correspondence meansˢ δ γ clear foreign (whole τ v) (whole-some τ v) (unique (value-eq τ)) (observe τ (f γ)) v
        (λ ω → reads-observe τ ω (f γ) v) public

      after-fields : Fields → Tree (Val τ)
      after-fields ab = observe τ (the-arm t γ ab)

      private
        the-link : observe τ (f γ) ≡ (forceᴾ (the-pair t γ) >>=ᵀ after-fields)
        the-link = linkˢ t (observe-asks τ) γ

      -- A source derivation is a way of making the pair and a way through the arm, and
      -- its final decisions are the least union of theirs.
      through-fields : Answerᴹ ≅ Dependent δ (forceᴾ (the-pair t γ)) after-fields v
      through-fields = in-two (forceᴾ (the-pair t γ)) after-fields the-link

      field-labels : (x : Answerᴹ) → let ab , p , q , _ = to through-fields x in
        Least (final δ (forceᴾ (the-pair t γ)) p) (final δ (after-fields ab) q) (ended x)
      field-labels = labels (forceᴾ (the-pair t γ)) after-fields the-link

------------------------------------------------------------------------
-- 5. A closed program

module _ {τ : Ty} {s : Scoped ∅ τ} (f : Supply → Lifted τ) {A : Region} (t : Trˢ s (λ _ → f []) A) (v : Val τ) where
  private module O = Observedˢ t [] tt (λ _ _ → refl) (λ i ()) v

  private
    none-asked : O.Answerᴹ ≅ (_yieldsˢ_ {τ} s v)
    none-asked = iso (λ { (_ , _ , d) → d }) (λ d → tt , refl , d) (λ { (_ , r , d) → cong (λ r → tt , r , d) (tt-prop refl r) }) (λ _ → refl)

  closedˢ : (_yieldsˢ_ {τ} s v) ≅ Derivation [] (observe τ (f [])) v
  closedˢ = flip≅ (O.answers≅ ∘≅ none-asked)

  -- The final decisions of the program are those that `t` reads off the source.
  closed-labelsˢ : (d : _yieldsˢ_ {τ} s v) → final [] (observe τ (f [])) (to closedˢ d) ≈ choicesˢ t d
  closed-labelsˢ d i = trans (O.same-end (from O.answers≅ x) i) (trans (cong (λ y → decided i (O.ended y)) (to-from O.answers≅ x))
    (trans (lookup-merge i (choicesˢ t d) []) (nothing-more (decided i (choicesˢ t d)))))
    where
    x : O.Answerᴹ
    x = tt , refl , d
    nothing-more : (n : Maybe Bool) → first n nothing ≡ n
    nothing-more nothing  = refl
    nothing-more (just _) = refl
