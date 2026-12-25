{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12G, part 3. The translation rule for a match on a pair, and what it is good
-- for. `Trᴾ m f A` says that the lifted computation `f` translates the match `m`. Its
-- premises are, as in Link.Translate, unfoldings, regions and translations of the
-- parts, and no semantic claim. `link` finds the runtime's bind in `f`, and `means`
-- gives `f` the source meaning of `m`, for any environment and any earlier decisions.
module CA12G.Pair where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand hiding (join)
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
open import Link.Correct using (Clear; Foreign; whole-some; value-eq)
open import CA9C.Partial using (Least; left-in; right-in; just-injective; first; lookup-merge)
open import CA10G.Sequence using (Dependent)
open import CA11G.Match using (Asks; observe-asks; demand-asks; two)
open import CA11G.Boundary using (Fields; forceᴾ)
open import CA12G.Source
open import CA12G.Correspond

------------------------------------------------------------------------
-- How a generated match on a pair unfolds. It isn't recursive, so there is one supply,
-- which `G` and `h` have been given already. Both branches of a choice of pairs go on
-- with that supply: only one of them can be taken.

record Unfoldsᴾ {Γ : Ctx} {τ : Ty} (G : Pairᴸ → Envᴸ Γ → Lifted τ) (h : Envᴸ (Γ ▸ nat ▸ nat) → Lifted τ) : Set where
  field
    at-pair   : (a b : Natᴸ) (γ : Envᴸ Γ) → G (pairᴸ a b) γ ≡ h ((γ , a) , b)
    at-choice : (i : ID) (l r : Pairᴸ) (γ : Envᴸ Γ) → G (choiceᴾ i l r) γ ≡ choiceOf τ i (G l γ) (G r γ)
    at-fail   : (γ : Envᴸ Γ) → Fails τ (G failᴾ γ)

record Trᴾ {Γ : Ctx} {τ : Ty} (m : Matchᴾ Γ τ) (f : Envᴸ Γ → Lifted τ) (A B : Region) : Set where
  field
    {G}        : Pairᴸ → Envᴸ Γ → Lifted τ
    {g}        : Envᴸ Γ → Pairᴸ
    {h}        : Envᴸ (Γ ▸ nat ▸ nat) → Lifted τ
    calls      : (γ : Envᴸ Γ) → f γ ≡ G (g γ) γ
    unfolds    : Unfoldsᴾ G h
    scrutineeᵗ : Tr Γ (nat ⊗ nat) (scrutinee m) g A
    bodyᵗ      : Tr (Γ ▸ nat ▸ nat) τ (body m) h B
    apart      : Apart A B

------------------------------------------------------------------------
-- 1. Operationally: the pair is forced to its constructor, and the arm gets both
-- fields unevaluated. This holds for every observer that asks for a result.

module _ {Γ : Ctx} {τ : Ty} {G : Pairᴸ → Envᴸ Γ → Lifted τ} {h : Envᴸ (Γ ▸ nat ▸ nat) → Lifted τ} (u : Unfoldsᴾ G h) where

  arm : Envᴸ Γ → Fields → Lifted τ
  arm γ (a , b) = h ((γ , a) , b)

  pair-is-bind : {V : Set} {O : Lifted τ → Tree V} → Asks τ O → (t : Pairᴸ) (γ : Envᴸ Γ) → O (G t γ) ≡ (forceᴾ t >>=ᵀ λ ab → O (arm γ ab))
  pair-is-bind {O = O} o (pairᴸ a b)     γ = cong O (Unfoldsᴾ.at-pair u a b γ)
  pair-is-bind {O = O} o (choiceᴾ i l r) γ = trans (cong O (Unfoldsᴾ.at-choice u i l r γ))
    (trans (Asks.at-choice o i _ _) (two (choice i) (pair-is-bind o l γ) (pair-is-bind o r γ)))
  pair-is-bind {O = O} o failᴾ           γ = Asks.at-fail o _ (Unfoldsᴾ.at-fail u γ)

------------------------------------------------------------------------
-- 2. Under decisions `ω`: what the match reads, by recursion on the lifted pair

private
  -- A part of a pair whose constructor is there.
  Built : Natᵖ → Natᵖ → Part (nat ⊗ nat) → Set
  Built p q v = AtMost (nat ⊗ nat) (pairᵖ p q) v

  not-nothing : {A : Set} (τ : Ty) (r : Part τ) → Some τ r → AtMost τ r (nothingOf τ) → A
  not-nothing nat     (sucᵖ _)    s ()
  not-nothing nat     zeroᵖ       s ()
  not-nothing (σ ⊗ τ) (pairᵖ _ _) s ()

module _ {Γ : Ctx} {τ : Ty} {b : Exp (Γ ▸ nat ▸ nat) τ} {G : Pairᴸ → Envᴸ Γ → Lifted τ} {h : Envᴸ (Γ ▸ nat ▸ nat) → Lifted τ} {B : Region}
  (u : Unfoldsᴾ G h) (tb : Tr (Γ ▸ nat ▸ nat) τ b h B) (ω : Decisions) (γ : Envᴸ Γ) where

  private
    along : (r : Part τ) {t u : Lifted τ} → t ≡ u → AtMost τ r (read τ ω t) → AtMost τ r (read τ ω u)
    along r = subst (λ t → AtMost τ r (read τ ω t))

  -- What the body derives from the parts `p` and `q` of the fields can be read.
  body-readable : (t : Pairᴸ) (ρ : Env Γ) (p q : Natᵖ) {y : Yield (Γ ▸ nat ▸ nat) τ} (k : ((ρ , p) , q) ⊢ b ⇓ y)
                → Built p q (readᴾ ω t) → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (choices tb k) ω → AtMost τ (snd y) (read τ ω (G t γ))
  body-readable (pairᴸ a c) ρ p q {y} k (i , j) e d = along (snd y) (sym (Unfoldsᴾ.at-pair u a c γ)) (covers tb ω ((γ , a) , c) k ((e , i) , j) d)
  body-readable failᴾ ρ p q k () e d
  body-readable (choiceᴾ i l r) ρ p q {y} k v e d = along (snd y) (sym (Unfoldsᴾ.at-choice u i l r γ)) (go (decided i ω) refl v)
    where
    go : (n : Maybe Bool) → decided i ω ≡ n → Built p q (pick n none (readᴾ ω l) (readᴾ ω r)) → AtMost τ (snd y) (read τ ω (choiceOf τ i (G l γ) (G r γ)))
    go nothing      n ()
    go (just false) n v = chosen ω i _ _ (snd y) false n (body-readable l ρ p q k v e d)
    go (just true)  n v = chosen ω i _ _ (snd y) true  n (body-readable r ρ p q k v e d)

  -- And what can be read, the body derives from some parts of the fields. The pair
  -- has been constructed, also where both parts are nothing.
  BodyFinds : Pairᴸ → Part τ → Set
  BodyFinds t r = Σ (Natᵖ × Natᵖ) λ { (p , q) → Built p q (readᴾ ω t) × Σ (Env Γ) λ Θ → AtMostᴱ Γ Θ (readᴱ Γ ω γ) ×
    ((θ : Env Γ) → AtMostᴱ Γ Θ θ → Σ (((θ , p) , q) ⊢ b ⇓ (((Θ , p) , q) , r)) λ k → Kept (choices tb k) ω) }

  body-derived : (t : Pairᴸ) (r : Part τ) → Some τ r → AtMost τ r (read τ ω (G t γ)) → BodyFinds t r
  body-derived failᴾ r s a = not-nothing τ r s (subst (AtMost τ r) (read-fails τ ω _ (Unfoldsᴾ.at-fail u γ)) a)
  body-derived (pairᴸ a c) r s e with finds tb ω ((γ , a) , c) r s (along r (Unfoldsᴾ.at-pair u a c γ) e)
  ... | ((Θ , p) , q) , ((f , i) , j) , d = (p , q) , (i , j) , Θ , f , λ θ g → d ((θ , p) , q) ((g , reflᴺ p) , reflᴺ q)
  body-derived (choiceᴾ i l r′) r s e = go (decided i ω) refl (subst (AtMost τ r) (read-choice τ ω i _ _) (along r (Unfoldsᴾ.at-choice u i l r′ γ) e))
    where
    -- The parts that the taken branch shows are those that the choice shows.
    up : {n : Maybe Bool} → decided i ω ≡ n → (t : Pairᴸ) → readᴾ ω t ≡ pick n none (readᴾ ω l) (readᴾ ω r′) → BodyFinds t r → BodyFinds (choiceᴾ i l r′) r
    up n t v ((p , q) , w , rest) = (p , q) , subst (λ m → Built p q (pick m none (readᴾ ω l) (readᴾ ω r′))) (sym n) (subst (Built p q) v w) , rest
    go : (n : Maybe Bool) → decided i ω ≡ n → AtMost τ r (pick n (nothingOf τ) (read τ ω (G l γ)) (read τ ω (G r′ γ))) → BodyFinds (choiceᴾ i l r′) r
    go nothing      n a = not-nothing τ r s a
    go (just false) n a = up n l  refl (body-derived l r s a)
    go (just true)  n a = up n r′ refl (body-derived r′ r s a)

-- The fields that forcing finds are those that are read there.
as-pair : Fields → Pairᴸ
as-pair (a , b) = pairᴸ a b

forced : (ω : Decisions) (t : Pairᴸ) (ab : Fields) (v : Part (nat ⊗ nat))
       → follow ω (forceᴾ t) ≡ just ab → AtMost (nat ⊗ nat) v (readᴾ ω t) → AtMost (nat ⊗ nat) v (readᴾ ω (as-pair ab))
forced ω (pairᴸ a b) ab v e x = subst (λ ab → AtMost (nat ⊗ nat) v (readᴾ ω (as-pair ab))) (just-injective e) x
forced ω failᴾ       ab v e x = ⊥-elim (nothing≢just e)
forced ω (choiceᴾ i l r) ab v e x = go (decided i ω) e x
  where
  go : (n : Maybe Bool) → pick n nothing (follow ω (forceᴾ l)) (follow ω (forceᴾ r)) ≡ just ab → AtMost (nat ⊗ nat) v (pick n none (readᴾ ω l) (readᴾ ω r))
     → AtMost (nat ⊗ nat) v (readᴾ ω (as-pair ab))
  go nothing      e x = ⊥-elim (nothing≢just e)
  go (just false) e x = forced ω l ab v e x
  go (just true)  e x = forced ω r ab v e x

------------------------------------------------------------------------
-- 3. The six facts, so the theorem of Correspond.agda holds of the match

module _ {Γ : Ctx} {τ : Ty} {m : Matchᴾ Γ τ} {f : Envᴸ Γ → Lifted τ} {A B : Region} (t : Trᴾ m f A B) where
  open Trᴾ t

  -- The labels of the scrutinee's derivation, and then those of the body's.
  choicesᴾ : {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ m ⇓ᴾ y → Decisions
  choicesᴾ (_ , d , _ , k , _) = choices scrutineeᵗ d ++ choices bodyᵗ k

  private
    of-scrutinee : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) → Decisions
    of-scrutinee (_ , d , _) = choices scrutineeᵗ d
    of-body : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) → Decisions
    of-body (_ , _ , _ , k , _) = choices bodyᵗ k

    in-first : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) → Within A (of-scrutinee d)
    in-first (_ , d , _) = within-region scrutineeᵗ d
    in-second : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) → Within B (of-body d)
    in-second (_ , _ , _ , k , _) = within-region bodyᵗ k

    withinᴾ : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) → Within (A ∪ B) (choicesᴾ d)
    withinᴾ d i b x with ∈-++⁻ (of-scrutinee d) x
    ... | inl y = inl (in-first d i b y)
    ... | inr y = inr (in-second d i b y)

    -- The one use of `apart`.
    singleᴾ : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) → OneWay (choicesᴾ d)
    singleᴾ x@(_ , d , _ , k , _) i b c v w with ∈-++⁻ (of-scrutinee x) v | ∈-++⁻ (of-scrutinee x) w
    ... | inl v | inl w = one-way scrutineeᵗ d i b c v w
    ... | inr v | inr w = one-way bodyᵗ k i b c v w
    ... | inl v | inr w = ⊥-elim (apart i (in-first x i b v) (in-second x i c w))
    ... | inr v | inl w = ⊥-elim (apart i (in-first x i c w) (in-second x i b v))

    readableᴾ : (ω : Decisions) (γ : Envᴸ Γ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y)
              → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (choicesᴾ d) ω → AtMost τ (snd y) (read τ ω (f γ))
    readableᴾ ω γ {ρ} (_ , d , (((_ , p) , q) , r) , k , refl , refl) a x = subst (λ t → AtMost τ r (read τ ω t)) (sym (calls γ))
      (body-readable unfolds bodyᵗ ω γ (g γ) ρ p q k (covers scrutineeᵗ ω γ d a (kept-first (choices scrutineeᵗ d) (choices bodyᵗ k) ω x)) a
        (kept-second (choices scrutineeᵗ d) (choices bodyᵗ k) ω x))

    derivedᴾ : (ω : Decisions) (γ : Envᴸ Γ) (r : Part τ) → Some τ r → AtMost τ r (read τ ω (f γ))
             → Σ (Env Γ) λ Δ → AtMostᴱ Γ Δ (readᴱ Γ ω γ) × Σ (Δ ⊢ m ⇓ᴾ (Δ , r)) λ d → Kept (choicesᴾ d) ω
    derivedᴾ ω γ r s a with body-derived unfolds bodyᵗ ω γ (g γ) r s (subst (λ t → AtMost τ r (read τ ω t)) (calls γ) a)
    -- The scrutinee is asked for `pairᵖ p q`, which is something even if `p` and `q` are nothing.
    ... | (p , q) , v , Θ , e , body-from with finds scrutineeᵗ ω γ (pairᵖ p q) tt v
    ...   | Δ , e′ , pair-from =
      let ρ  = readᴱ Γ ω γ
          d , i = pair-from (Meaning.Demand.join Γ Δ Θ) (joinᴱ-left Γ Δ Θ ρ e′ e)
          k , j = body-from (Meaning.Demand.join Γ Δ Θ) (joinᴱ-right Γ Δ Θ ρ e′ e)
      in _ , joinᴱ-least Γ Δ Θ ρ e′ e , (_ , d , _ , k , refl , refl) , kept-both (choices scrutineeᵗ d) (choices bodyᵗ k) ω i j

    sameᴾ : (ω : Decisions) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ m ⇓ᴾ y) (c : θ ⊢ m ⇓ᴾ z) → Kept (choicesᴾ d) ω → Kept (choicesᴾ c) ω → Sameᴾ m d c
    sameᴾ ω (_ , d , _ , k , _) (_ , c , _ , l , _) x y =
        kept-same scrutineeᵗ ω d c (kept-first (choices scrutineeᵗ d) (choices bodyᵗ k) ω x) (kept-first (choices scrutineeᵗ c) (choices bodyᵗ l) ω y)
      , kept-same bodyᵗ ω k l (kept-second (choices scrutineeᵗ d) (choices bodyᵗ k) ω x) (kept-second (choices scrutineeᵗ c) (choices bodyᵗ l) ω y)

    aloneᴾ : (ω : Decisions) {Δ Θ : Env Γ} {r : Part τ} (d : Δ ⊢ m ⇓ᴾ (Δ , r)) (c : Θ ⊢ m ⇓ᴾ (Θ , r)) → Fitsᴱ Γ Δ Θ
           → Kept (choicesᴾ d) ω → Kept (choicesᴾ c) ω → _≡_ {A = Σ (Env Γ) λ Δ → Δ ⊢ m ⇓ᴾ (Δ , r)} (Δ , d) (Θ , c)
    aloneᴾ ω {r = r} d c f x y = go (match-demand-once m d c f s refl) d c s
      where
      s = sameᴾ ω d c x y
      go : {Δ Θ : Env Γ} → Δ ≡ Θ → (d : Δ ⊢ m ⇓ᴾ (Δ , r)) (c : Θ ⊢ m ⇓ᴾ (Θ , r)) → Sameᴾ m d c → _≡_ {A = Σ (Env Γ) λ Δ → Δ ⊢ m ⇓ᴾ (Δ , r)} (Δ , d) (Θ , c)
      go refl d c s = cong (_ ,_) (unique-match m d c s)

  meansᴾ : Means Γ τ f (A ∪ B)
  meansᴾ = record { Way = λ ρ y → ρ ⊢ m ⇓ᴾ y ; own = choicesᴾ ; inside = withinᴾ ; single = singleᴾ ; readable = readableᴾ ; derived = derivedᴾ ; alone = aloneᴾ }

  ------------------------------------------------------------------------
  -- 4. What a client gets. Everywhere `δ` is what the caller has decided.

  link : {V : Set} {O : Lifted τ → Tree V} → Asks τ O → (γ : Envᴸ Γ) → O (f γ) ≡ (forceᴾ (g γ) >>=ᵀ λ ab → O (arm unfolds γ ab))
  link {O = O} o γ = trans (cong O (calls γ)) (pair-is-bind unfolds o (g γ) γ)

  module _ (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear (A ∪ B) δ) (foreign : Foreign Γ (A ∪ B) γ) where

    -- (a) Any demand for some part of the result. This is the statement for use inside
    -- a larger program, where the match stands under someone else's demand.
    module Demanded (r : Part τ) (some : Some τ r) where
      open Correspondence meansᴾ δ γ clear foreign r some tt-prop (demand τ (f γ) r) tt (λ ω → reads-demand τ ω (f γ) r) public

      demanded : Derivation δ (demand τ (f γ) r) tt ≅ Answerᴹ
      demanded = answers≅
      demanded-in-two : Answerᴹ ≅ Dependent δ (forceᴾ (g γ)) (λ ab → demand τ (arm unfolds γ ab) r) tt
      demanded-in-two = in-two (forceᴾ (g γ)) (λ ab → demand τ (arm unfolds γ ab) r) (link (demand-asks τ r some) γ)

    -- (b) The generated observer, which reads the result to its end.
    module Observed (v : Val τ) where
      open Correspondence meansᴾ δ γ clear foreign (whole τ v) (whole-some τ v) (unique (value-eq τ)) (observe τ (f γ)) v
        (λ ω → reads-observe τ ω (f γ) v) public

      after-pair : Fields → Tree (Val τ)
      after-pair ab = observe τ (arm unfolds γ ab)

      private
        the-link : observe τ (f γ) ≡ (forceᴾ (g γ) >>=ᵀ after-pair)
        the-link = link (observe-asks τ) γ

      through-pair : Answerᴹ ≅ Dependent δ (forceᴾ (g γ)) after-pair v
      through-pair = in-two (forceᴾ (g γ)) after-pair the-link

      pair-labels : (x : Answerᴹ) → let ab , p , q , _ = to through-pair x in
        Least (final δ (forceᴾ (g γ)) p) (final δ (after-pair ab) q) (ended x)
      pair-labels = labels (forceᴾ (g γ)) after-pair the-link

      -- What the source demands of the two fields can be read from the two values
      -- that the program found in the pair.
      asked-fields : Answerᴹ → Part (nat ⊗ nat)
      asked-fields (_ , _ , (_ , v) , _) = v

      same-fields : (x : Answerᴹ) → AtMost (nat ⊗ nat) (asked-fields x) (readᴾ (ended x) (as-pair (fst (to through-pair x))))
      same-fields x@(Δ , r , (_ , w) , d , _ , k , _) =
        forced (ended x) (g γ) _ w
          (followed δ (ended x) (forceᴾ (g γ)) (fst (snd (to through-pair x))) (left-in (pair-labels x)))
          (covers scrutineeᵗ (ended x) γ d (holds (reads-env Γ (ended x) γ Δ) (followed δ (ended x) (demandᴱ Γ γ Δ) r (right-in (ended-least x))))
            (kept-first (choices scrutineeᵗ d) (choices bodyᵗ k) (ended x) (keeps-mine x)))

------------------------------------------------------------------------
-- 5. A closed program

module _ {τ : Ty} {m : Matchᴾ ∅ τ} (f : Supply → Lifted τ) {A B : Region} (t : Trᴾ m (λ _ → f []) A B) (v : Val τ) where
  private module O = Observed t [] tt (λ _ _ → refl) (λ i ()) v

  no-variables : O.Answerᴹ ≅ (_yieldsᴾ_ {τ} m v)
  no-variables = iso (λ { (_ , _ , d) → d }) (λ d → tt , refl , d) (λ { (_ , r , d) → cong (λ r → tt , r , d) (tt-prop refl r) }) (λ _ → refl)

  closedᴾ : (_yieldsᴾ_ {τ} m v) ≅ Derivation [] (observe τ (f [])) v
  closedᴾ = flip≅ (O.answers≅ ∘≅ no-variables)

  -- The program's derivation ends with the labels that `t` reads off the source's.
  closed-labels : (d : _yieldsᴾ_ {τ} m v) → final [] (observe τ (f [])) (to closedᴾ d) ≈ choicesᴾ t d
  closed-labels d i = trans (O.same-end (from O.answers≅ x) i) (trans (cong (λ y → decided i (O.ended y)) (to-from O.answers≅ x))
    (trans (lookup-merge i (choicesᴾ t d) []) (nothing-more (decided i (choicesᴾ t d)))))
    where
    x : O.Answerᴹ
    x = tt , refl , d
    nothing-more : (n : Maybe Bool) → first n nothing ≡ n
    nothing-more nothing  = refl
    nothing-more (just _) = refl
