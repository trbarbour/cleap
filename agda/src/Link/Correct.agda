{-# OPTIONS --safe --cubical-compatible #-}

-- What a translation is good for. `open-correct`: the derivations that demand `p`
-- of `f γ` correspond one to one with a demand on the variables together with a
-- source derivation from that demand to `p`. This holds for any lifted values `γ`,
-- also partly evaluated or failing ones, ones that share choices, and ones whose
-- choices the caller has decided. The caller owes two premises: nothing has been
-- decided in the region of `f`, and no value in `γ` holds an identity of it.
-- `closed-correct` is the statement of Link.Statement for a program.
module Link.Correct where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (_≟ᵖ_)
open import Meaning.Approximation
open import Meaning.Decisions
open import Link.Statement using (Agrees; flip≅)
open import Link.Follow
open import Link.Read
open import Link.Translate
open import Link.Decided
open import Link.OneWay
open import Link.Alike
open import Link.Covers
open import Link.Finds

------------------------------------------------------------------------
-- The caller's premises

Clear : Region → Decisions → Set
Clear A δ = (i : ID) → A ∋ i → decided i δ ≡ nothing

Foreign : (Γ : Ctx) → Region → Envᴸ Γ → Set
Foreign Γ A γ = (i : ID) → Insideᴱ Γ i γ → A ∋ i → ⊥

------------------------------------------------------------------------
-- The decisions `δ` of a source derivation, added to a state `θ` that has decided
-- nothing in their region. This is the only use of `one-way`.

private
  all : (ω : Decisions) → Into ω ω
  all ω _ _ e = e

  found : (i : ID) (b : Bool) (δ θ : Decisions) → (i , b) ∈ δ → Σ Bool λ c → ((i , c) ∈ δ) × (decided i (δ ++ θ) ≡ just c)
  found i b ((j , c) ∷ δ) θ m with same-id i j
  ... | yes refl = c , inl refl , decided-here i c (δ ++ θ)
  found i b ((j , c) ∷ δ) θ (inl e) | no n = ⊥-elim (n (cong fst (sym e)))
  found i b ((j , c) ∷ δ) θ (inr m) | no n =
    let d , o , h = found i b δ θ m in d , inr o , trans (decided-other i j c (δ ++ θ) n) h

  -- A lookup finds one of `δ`, or what `θ` has.
  source : (i : ID) (δ θ : Decisions) → (Σ Bool λ c → ((i , c) ∈ δ) × (decided i (δ ++ θ) ≡ just c)) ⊎ (decided i (δ ++ θ) ≡ decided i θ)
  source i []            θ = inr refl
  source i ((j , c) ∷ δ) θ with same-id i j
  ... | yes refl = inl (c , inl refl , decided-here i c (δ ++ θ))
  ... | no n with source i δ θ
  ...   | inl (d , o , h) = inl (d , inr o , trans (decided-other i j c (δ ++ θ) n) h)
  ...   | inr h = inr (trans (decided-other i j c (δ ++ θ) n) h)

  added-kept : (δ θ : Decisions) → OneWay δ → Kept δ (δ ++ θ)
  added-kept δ θ one i b m = let c , n , h = found i b δ θ m in trans h (cong just (one i c b n m))

  added-into : (A : Region) (δ θ : Decisions) → Within A δ → Clear A θ → Into θ (δ ++ θ)
  added-into A δ θ w clear i b e with source i δ θ
  ... | inl (c , m , _) = ⊥-elim (nothing≢just (trans (sym (clear i (w i c m))) e))
  ... | inr h = trans h e

  added-least : (δ θ ω : Decisions) → Kept δ ω → Into θ ω → Into (δ ++ θ) ω
  added-least δ θ ω k f i b e with source i δ θ
  ... | inl (c , m , h) = trans (k i c m) (trans (sym h) e)
  ... | inr h = f i b (trans (sym h) e)

  -- What two sets of decisions read from one value, if one `ω` keeps both, fits.
  fits-by : (Γ : Ctx) (Δ Θ ρ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → Fitsᴱ Γ Δ Θ
  fits-by ∅       Δ       Θ       ρ       a       b       = tt
  fits-by (Γ ▸ τ) (Δ , p) (Θ , q) (ρ , r) (a , c) (b , d) = fits-by Γ Δ Θ ρ a b , fits-below τ p q r r c d (fits-refl τ r)

------------------------------------------------------------------------
-- The correspondence, for a search tree `T` that succeeds with `v` exactly when it
-- can read `p` from `f γ`

-- A demand `Δ` on the variables, made from the state `δ`, and a derivation from it.
Answer : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Decisions → Envᴸ Γ → Part τ → Set
Answer {Γ} e δ γ p = Σ (Env Γ) λ Δ → Derivation δ (demandᴱ Γ γ Δ) tt × (Δ ⊢ e ⇓ (Δ , p))

module Correspondence {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → Lifted τ} {A : Region} (t : Tr Γ τ e f A)
  (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear A δ) (foreign : Foreign Γ A γ) (p : Part τ) (some : Some τ p)
  {V : Set} (u : {x y : V} → Prop (x ≡ y)) (T : Tree V) (v : V) (reads-T : (ω : Decisions) → Reads ω T v (AtMost τ p (read τ ω (f γ)))) where

  -- The state after the demand on the variables, and after the whole of an answer.
  asked ended : Answer e δ γ p → Decisions
  asked (Δ , r , d) = final δ (demandᴱ Γ γ Δ) r
  ended x@(_ , _ , d) = choices t d ++ asked x

  private
    F : Derivation δ T v → Decisions
    F = final δ T

    -- An answer whose decisions `ω` has made.
    By : Answer e δ γ p → Decisions → Set
    By x ω = Into (asked x) ω × Kept (choices t (snd (snd x))) ω

    forth : (a : Derivation δ T v) → Σ (Answer e δ γ p) λ x → By x (F a)
    forth a = go (finds t ω γ p some (holds (reads-T ω) (followed δ ω T a (all ω))))
      where
      ω = F a
      go : Finds t ω (readᴱ Γ ω γ) p → Σ (Answer e δ γ p) λ x → By x ω
      go (Δ , b , derive) =
        let r , g = led δ ω (demandᴱ Γ γ Δ) (final-keeps δ T a) (reached (reads-env Γ ω γ Δ) b)
            d , k = derive Δ (atMostᴱ-refl Γ Δ)
        in (Δ , r , d) , g , k

    -- What an answer demands can be read once its decisions are made.
    in-reach : (x : Answer e δ γ p) (ω : Decisions) → Into (asked x) ω → AtMostᴱ Γ (fst x) (readᴱ Γ ω γ)
    in-reach (Δ , r , d) ω f = holds (reads-env Γ ω γ Δ) (followed δ ω (demandᴱ Γ γ Δ) r f)

    still-clear : (x : Answer e δ γ p) → Clear A (asked x)
    still-clear (Δ , r , d) i a = trans (final-outside δ (demandᴱ Γ γ Δ) r i λ o → foreign i (env-holds Γ i γ Δ o) a) (clear i a)

    by-ended : (x : Answer e δ γ p) → By x (ended x)
    by-ended x@(_ , _ , d) = added-into A (choices t d) (asked x) (within-region t d) (still-clear x) , added-kept (choices t d) (asked x) (one-way t d)

    back : (x : Answer e δ γ p) → Σ (Derivation δ T v) λ a → Into (F a) (ended x)
    back x@(Δ , r , d) = led δ (ended x) T (into-trans δ (asked x) (ended x) (final-keeps δ (demandᴱ Γ γ Δ) r) (fst (by-ended x)))
      (reached (reads-T (ended x)) (covers t (ended x) γ d (in-reach x (ended x) (fst (by-ended x))) (snd (by-ended x))))

    -- One `ω` has made the decisions of at most one answer.
    one-answer : (x y : Answer e δ γ p) (ω : Decisions) → By x ω → By y ω → x ≡ y
    one-answer x@(Δ , r , d) y@(Θ , s , c) ω (f , k) (g , l) = go (demand-once e d c fit same refl) r d s c f g same
      where
      fit : Fitsᴱ Γ Δ Θ
      fit = fits-by Γ Δ Θ (readᴱ Γ ω γ) (in-reach x ω f) (in-reach y ω g)
      same : Same e d c
      same = kept-same t ω d c k l
      go : {Δ Θ : Env Γ} → Δ ≡ Θ → (r : Derivation δ (demandᴱ Γ γ Δ) tt) (d : Δ ⊢ e ⇓ (Δ , p)) (s : Derivation δ (demandᴱ Γ γ Θ) tt) (c : Θ ⊢ e ⇓ (Θ , p))
         → Into (final δ (demandᴱ Γ γ Δ) r) ω → Into (final δ (demandᴱ Γ γ Θ) s) ω → Same e d c → _≡_ {A = Answer e δ γ p} (Δ , r , d) (Θ , s , c)
      go {Δ} refl r d s c f g h = cong (Δ ,_) (pair≡ (led-once tt-prop δ ω (demandᴱ Γ γ Δ) r s f g) (unique-derivation e d c h))

    round-T : (a : Derivation δ T v) → fst (back (fst (forth a))) ≡ a
    round-T a = let x , f , k = forth a ; b , g = back x in
      led-once u δ (F a) T b a (into-trans (F b) (ended x) (F a) g (added-least (choices t (snd (snd x))) (asked x) (F a) k f)) (all (F a))

    round-x : (x : Answer e δ γ p) → fst (forth (fst (back x))) ≡ x
    round-x x = let a , f = back x ; y , g , k = forth a in
      one-answer y x (ended x) (into-trans (asked y) (F a) (ended x) g f , λ i b m → f i b (k i b m)) (by-ended x)

  answers≅ : Derivation δ T v ≅ Answer e δ γ p
  answers≅ = iso (λ a → fst (forth a)) (λ x → fst (back x)) round-T round-x

  -- Corresponding ones end in the same state, as far as lookups tell. In particular
  -- the program has decided no choice of the caller's but those that its demand on
  -- the variables needs (`elsewhere-asked`).
  same-end : (a : Derivation δ T v) → final δ T a ≈ ended (to answers≅ a)
  same-end a = let x , f , k = forth a in into-both (F a) (ended x)
    (subst (λ b → Into (F b) (ended x)) (round-T a) (snd (back x))) (added-least (choices t (snd (snd x))) (asked x) (F a) k f)

  elsewhere-asked : (a : Derivation δ T v) (i : ID) → (A ∋ i → ⊥) → decided i (final δ T a) ≡ decided i (asked (to answers≅ a))
  elsewhere-asked a i n with source i (choices t (snd (snd (to answers≅ a)))) (asked (to answers≅ a))
  ... | inl (c , m , _) = ⊥-elim (n (within-region t (snd (snd (to answers≅ a))) i c m))
  ... | inr h = trans (same-end a i) h

------------------------------------------------------------------------
-- For an open function: to demand `p` of the result

module _ {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → Lifted τ} {A : Region} (t : Tr Γ τ e f A)
  (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear A δ) (foreign : Foreign Γ A γ) (p : Part τ) (some : Some τ p) where

  private
    module C = Correspondence t δ γ clear foreign p some tt-prop (demand τ (f γ) p) tt (λ ω → reads-demand τ ω (f γ) p)

  open-correct : Derivation δ (demand τ (f γ) p) tt ≅ Answer e δ γ p
  open-correct = C.answers≅

  open-elsewhere : (a : Derivation δ (demand τ (f γ) p) tt) (i : ID) → (A ∋ i → ⊥)
                 → decided i (final δ (demand τ (f γ) p) a) ≡ decided i (final δ (demandᴱ Γ γ (fst (to open-correct a))) (fst (snd (to open-correct a))))
  open-elsewhere = C.elsewhere-asked

------------------------------------------------------------------------
-- For a closed program: what a client observes

value-eq : (τ : Ty) → Discrete (Val τ)
value-eq nat     = _≟_
value-eq (σ ⊗ τ) (a , b) (c , d) with value-eq σ a c | value-eq τ b d
... | yes e | yes f = yes (pair≡ e f)
... | no n  | _     = no (n ∘ cong fst)
... | yes _ | no n  = no (n ∘ cong snd)

whole-some : (τ : Ty) (v : Val τ) → Some τ (whole τ v)
whole-some nat     zero    = tt
whole-some nat     (suc n) = tt
whole-some (σ ⊗ τ) (a , b) = tt

closed-correct : {τ : Ty} {e : Exp ∅ τ} (f : Supply → Lifted τ) {A : Region} → Tr ∅ τ e (λ _ → f []) A → Agrees e f (observe τ)
closed-correct {τ} {e} f {A} t v = flip≅ (C.answers≅ ∘≅ no-variables)
  where
  module C = Correspondence t [] tt (λ i _ → refl) (λ i ()) (whole τ v) (whole-some τ v) (unique (value-eq τ)) (observe τ (f [])) v
    (λ ω → reads-observe τ ω (f []) v)
  no-variables : Answer e [] tt (whole τ v) ≅ (_yields_ {τ} e v)
  no-variables = iso (λ { (_ , _ , d) → d }) (λ d → tt , refl , d) (λ { (_ , r , d) → cong (λ r → tt , r , d) (tt-prop refl r) }) (λ _ → refl)
