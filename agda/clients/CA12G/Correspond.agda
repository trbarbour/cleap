{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12G, part 2. The theorem of Link.Correct, for any construct that comes with
-- six facts. Link.Correct states it for the rules of `Tr` alone, and its proof uses
-- nothing else of them. `Means` names the facts, `of-translation` shows that `Tr` has
-- them, and Pair.agda shows that the match on a pair has them.
module CA12G.Correspond where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand hiding (join; only)
open import Meaning.Approximation
open import Meaning.Decisions
open import Link.Statement using (flip≅)
open import Link.Follow
open import Link.Read
open import Link.Translate hiding (below)
open import Link.Decided
open import Link.OneWay
open import Link.Alike
open import Link.Covers
open import Link.Finds
open import Link.Correct using (Clear; Foreign)
open import CA9C.Partial
open import CA10G.Sequence using (Dependent)
open import CA11G.Source using (module Linked; least-≈)

-- `f` is a lifted computation, `A` holds the choices that it makes of its own, and
-- `Way ρ (Δ , p)` holds the source derivations of `p` that demand `Δ` of `ρ`.
record Means (Γ : Ctx) (τ : Ty) (f : Envᴸ Γ → Lifted τ) (A : Region) : Set₁ where
  field
    Way      : Env Γ → Yield Γ τ → Set
    own      : {ρ : Env Γ} {y : Yield Γ τ} → Way ρ y → Decisions
    inside   : {ρ : Env Γ} {y : Yield Γ τ} (d : Way ρ y) → Within A (own d)
    single   : {ρ : Env Γ} {y : Yield Γ τ} (d : Way ρ y) → OneWay (own d)
    -- What is derived can be read, once its decisions are made,
    readable : (ω : Decisions) (γ : Envᴸ Γ) {ρ : Env Γ} {y : Yield Γ τ} (d : Way ρ y)
             → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (own d) ω → AtMost τ (snd y) (read τ ω (f γ))
    -- what can be read is derived from what it demands,
    derived  : (ω : Decisions) (γ : Envᴸ Γ) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (f γ))
             → Σ (Env Γ) λ Δ → AtMostᴱ Γ Δ (readᴱ Γ ω γ) × Σ (Way Δ (Δ , p)) λ d → Kept (own d) ω
    -- and in one way for given decisions.
    alone    : (ω : Decisions) {Δ Θ : Env Γ} {p : Part τ} (d : Way Δ (Δ , p)) (c : Way Θ (Θ , p)) → Fitsᴱ Γ Δ Θ
             → Kept (own d) ω → Kept (own c) ω → _≡_ {A = Σ (Env Γ) λ Δ → Way Δ (Δ , p)} (Δ , d) (Θ , c)

of-translation : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → Lifted τ} {A : Region} → Tr Γ τ e f A → Means Γ τ f A
of-translation {Γ} {e = e} t = record
  { Way = λ ρ y → ρ ⊢ e ⇓ y ; own = choices t ; inside = within-region t ; single = one-way t ; readable = covers t
  ; derived = λ ω γ p s a → let Δ , b , d = finds t ω γ p s a in Δ , b , d Δ (atMostᴱ-refl Γ Δ)
  ; alone = λ ω d c f k l → let s = kept-same t ω d c k l in same (demand-once e d c f s refl) d c s }
  where
  same : {Δ Θ : Env Γ} {p : _} → Δ ≡ Θ → (d : Δ ⊢ e ⇓ (Δ , p)) (c : Θ ⊢ e ⇓ (Θ , p)) → Same e d c → _≡_ {A = Σ (Env Γ) λ Δ → Δ ⊢ e ⇓ (Δ , p)} (Δ , d) (Θ , c)
  same refl d c s = cong (_ ,_) (unique-derivation e d c s)

private
  fits-by : (Γ : Ctx) (Δ Θ ρ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → Fitsᴱ Γ Δ Θ
  fits-by ∅       Δ       Θ       ρ       a       b       = tt
  fits-by (Γ ▸ τ) (Δ , p) (Θ , q) (ρ , r) (a , c) (b , d) = fits-by Γ Δ Θ ρ a b , fits-below τ p q r r c d (fits-refl τ r)

  -- Lookups and entries say the same of decisions that decide nothing both ways.
  is-decided : (δ : Decisions) (i : ID) (b : Bool) → (i , b) ∈ δ → decided i δ ≡ nothing → ⊥
  is-decided []            i b () n
  is-decided ((j , c) ∷ δ) i b m n with same-id i j
  ... | yes s = nothing≢just (trans (sym n) (subst (λ x → decided i ((x , c) ∷ δ) ≡ just c) s (decided-here i c δ)))
  is-decided ((j , c) ∷ δ) i b (inl e) n | no d = d (sym (cong fst e))
  is-decided ((j , c) ∷ δ) i b (inr m) n | no d = is-decided δ i b m (trans (sym (decided-other i j c δ d)) n)

  kept-into : (δ ω : Decisions) → Kept δ ω → Into δ ω
  kept-into δ ω k i b e = k i b (entry i δ e)

  into-kept : (δ ω : Decisions) → OneWay δ → Into δ ω → Kept δ ω
  into-kept δ ω one f i b m = go (decided i δ) refl
    where
    go : (n : Maybe Bool) → decided i δ ≡ n → decided i ω ≡ just b
    go nothing  e = ⊥-elim (is-decided δ i b m e)
    go (just c) e = trans (f i c e) (cong just (one i c b (entry i δ e) m))

------------------------------------------------------------------------
-- The caller has decided `δ`, nothing of it in the region of `f`, and no variable
-- holds an identity of that region. `T` is any observation of `f γ` that succeeds
-- with `v` exactly where `p` can be read.

module Correspondence {Γ : Ctx} {τ : Ty} {f : Envᴸ Γ → Lifted τ} {A : Region} (M : Means Γ τ f A)
  (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear A δ) (foreign : Foreign Γ A γ) (p : Part τ) (some : Some τ p)
  {V : Set} (u : {x y : V} → Prop (x ≡ y)) (T : Tree V) (v : V) (reads-T : (ω : Decisions) → Reads ω T v (AtMost τ p (read τ ω (f γ)))) where
  open Means M

  -- A demand `Δ` on the variables, made from the state `δ`, and a derivation from it.
  Answerᴹ : Set
  Answerᴹ = Σ (Env Γ) λ Δ → Derivation δ (demandᴱ Γ γ Δ) tt × Way Δ (Δ , p)

  asked mine ended : Answerᴹ → Decisions
  asked (Δ , r , _) = final δ (demandᴱ Γ γ Δ) r
  mine  (_ , _ , d) = own d
  ended x = merge (mine x) (asked x)

  -- The label of a choice is that of the variables' demand or of the construct, not of both.
  ended-least : (x : Answerᴹ) → Least (mine x) (asked x) (ended x)
  ended-least x@(Δ , r , d) = merge-least (mine x) (asked x) λ i b c e e′ →
    let a = inside d i b (entry i (own d) e) in
    ⊥-elim (nothing≢just (trans (sym (trans (final-outside δ (demandᴱ Γ γ Δ) r i λ o → foreign i (env-holds Γ i γ Δ o) a) (clear i a))) e′))

  private
    all : (ω : Decisions) → Into ω ω
    all ω _ _ e = e

    F : Derivation δ T v → Decisions
    F = final δ T

    By : Answerᴹ → Decisions → Set
    By x ω = Into (asked x) ω × Kept (mine x) ω

    forth : (a : Derivation δ T v) → Σ Answerᴹ λ x → By x (F a)
    forth a =
      let ω = F a
          Δ , b , d , k = derived ω γ p some (holds (reads-T ω) (followed δ ω T a (all ω)))
          r , g = led δ ω (demandᴱ Γ γ Δ) (final-keeps δ T a) (reached (reads-env Γ ω γ Δ) b)
      in (Δ , r , d) , g , k

    in-reach : (x : Answerᴹ) (ω : Decisions) → Into (asked x) ω → AtMostᴱ Γ (fst x) (readᴱ Γ ω γ)
    in-reach (Δ , r , d) ω f = holds (reads-env Γ ω γ Δ) (followed δ ω (demandᴱ Γ γ Δ) r f)

    by-ended : (x : Answerᴹ) → By x (ended x)
    by-ended x@(_ , _ , d) = right-in (ended-least x) , into-kept (mine x) (ended x) (single d) (left-in (ended-least x))

    back : (x : Answerᴹ) → Σ (Derivation δ T v) λ a → Into (F a) (ended x)
    back x@(Δ , r , d) = led δ (ended x) T (into-trans δ (asked x) (ended x) (final-keeps δ (demandᴱ Γ γ Δ) r) (fst (by-ended x)))
      (reached (reads-T (ended x)) (readable (ended x) γ d (in-reach x (ended x) (fst (by-ended x))) (snd (by-ended x))))

    one-answer : (x y : Answerᴹ) (ω : Decisions) → By x ω → By y ω → x ≡ y
    one-answer x@(Δ , r , d) y@(Θ , s , c) ω (f , k) (g , l) =
      go (_ , d) (_ , c) (alone ω d c (fits-by Γ Δ Θ (readᴱ Γ ω γ) (in-reach x ω f) (in-reach y ω g)) k l) r s f g
      where
      go : (d c : Σ (Env Γ) λ Δ → Way Δ (Δ , p)) → d ≡ c → (r : Derivation δ (demandᴱ Γ γ (fst d)) tt) (s : Derivation δ (demandᴱ Γ γ (fst c)) tt)
         → Into (final δ (demandᴱ Γ γ (fst d)) r) ω → Into (final δ (demandᴱ Γ γ (fst c)) s) ω → _≡_ {A = Answerᴹ} (fst d , r , snd d) (fst c , s , snd c)
      go (Δ , d) .(Δ , d) refl r s f g = cong (λ r → Δ , r , d) (led-once tt-prop δ ω (demandᴱ Γ γ Δ) r s f g)

    F-least : (x : Answerᴹ) (ω : Decisions) → By x ω → Into (ended x) ω
    F-least x ω (f , k) = below (ended-least x) ω (kept-into (mine x) ω k) f

    round-T : (a : Derivation δ T v) → fst (back (fst (forth a))) ≡ a
    round-T a = let x , b = forth a ; c , g = back x in
      led-once u δ (F a) T c a (into-trans (F c) (ended x) (F a) g (F-least x (F a) b)) (all (F a))

    round-x : (x : Answerᴹ) → fst (forth (fst (back x))) ≡ x
    round-x x = let a , f = back x ; y , g , k = forth a in
      one-answer y x (ended x) (into-trans (asked y) (F a) (ended x) g f , λ i b m → f i b (k i b m)) (by-ended x)

  answers≅ : Derivation δ T v ≅ Answerᴹ
  answers≅ = iso (λ a → fst (forth a)) (λ x → fst (back x)) round-T round-x

  keeps-mine : (x : Answerᴹ) → Kept (mine x) (ended x)
  keeps-mine x = snd (by-ended x)

  -- Corresponding ones end with the same labels, as far as lookups tell.
  same-end : (a : Derivation δ T v) → final δ T a ≈ ended (to answers≅ a)
  same-end a = let x , b = forth a in into-both (F a) (ended x)
    (subst (λ b → Into (F b) (ended x)) (round-T a) (snd (back x))) (F-least x (F a) b)

  -- And where `T` runs `t` first and then `k`, these labels are the least union of
  -- those of the two parts, which both begin from `δ`.
  module _ {B : Set} (t : Tree B) (k : B → Tree V) (link : T ≡ (t >>=ᵀ k)) where
    private module L = Linked δ t k link {v}

    in-two : Answerᴹ ≅ Dependent δ t k v
    in-two = flip≅ answers≅ ∘≅ L.sequenced

    labels : (x : Answerᴹ) → let a , r , q , _ = to in-two x in Least (final δ t r) (final δ (k a) q) (ended x)
    labels x = let d = from answers≅ x ; _ , r , q , _ = to L.sequenced d in
      least-≈ (final δ t r) (final δ (k _) q) {final δ T d} {ended x}
        (λ i → trans (same-end d i) (cong (λ y → decided i (ended y)) (to-from answers≅ x))) (L.sequenced-least d)
