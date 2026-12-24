{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11G, part 2. The link of part 1 joined to CA10G's comparison and to the
-- meaning of the source. A translation `t` names the source match, the lifted program
-- and the region of its choices. `through-match` turns a source derivation, with the
-- demand it makes on the variables, into the head of the scrutinee, a way of forcing
-- it, and a way through the selected arm that begins again from the caller's
-- decisions. `labels` says that no branch label is lost or added.
module CA11G.Source where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand hiding (join; ε)
open import Meaning.Approximation
open import Link.Statement using (Agrees; flip≅)
open import Link.Follow
open import Link.Read
open import Link.Translate hiding (below)
open import Link.Decided
open import Link.OneWay using (one-way)
open import Link.Alike using (Kept)
open import Link.Covers using (covers)
open import Link.Correct
open import CA9C.Partial
open import CA10G.Sequence
open import CA11G.Match

------------------------------------------------------------------------
-- 1. On the lifted side alone, for any two trees that are equal

least-≈ : (δ ε : Decisions) {μ ν : Decisions} → μ ≈ ν → Least δ ε μ → Least δ ε ν
least-≈ δ ε {μ} {ν} s l = least (into-trans δ μ ν (left-in l) over) (into-trans ε μ ν (right-in l) over)
  λ ω f g → into-trans ν μ ω (into-≈ {ν} {μ} (≈-sym {μ} {ν} s)) (below l ω f g)
  where
  over : Into μ ν
  over = into-≈ {μ} {ν} s

module Linked {A B : Set} (δ : Decisions) {T : Tree B} (t : Tree A) (k : A → Tree B) (link : T ≡ (t >>=ᵀ k)) {v : B} where

  private
    -- The same derivation, in an equal tree.
    moved : {T U : Tree B} → T ≡ U → Corresponds δ T v U v
    moved refl = id≅ , λ _ _ → refl

  sequenced : Derivation δ T v ≅ Dependent δ t k v
  sequenced = fst (moved link) ∘≅ dependent≅ δ t k

  sequenced-least : (d : Derivation δ T v) → let a , p , q , _ = to sequenced d in Least (final δ t p) (final δ (k a) q) (final δ T d)
  sequenced-least d = let p = to (fst (moved link)) d ; _ , f , g , _ = to (dependent≅ δ t k) p in
    least-≈ (final δ t f) (final δ (k _) g) (≈-sym {final δ T d} {final δ (t >>=ᵀ k) p} (snd (moved link) d)) (dependent-least δ t k p)

------------------------------------------------------------------------
-- 2. With the source, for an open translated term under any earlier decisions

module Labelled {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → Lifted τ} {R : Region} (t : Tr Γ τ e f R)
  (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear R δ) (foreign : Foreign Γ R γ) (v : Val τ) where

  module C = Correspondence t δ γ clear foreign (whole τ v) (whole-some τ v) (unique (value-eq τ)) (observe τ (f γ)) v (λ ω → reads-observe τ ω (f γ) v)

  -- What a source derivation and its demand on the variables have decided: its own
  -- labels, which `t` reads off it, and those of the variables.
  Way : Set
  Way = Answer e δ γ (whole τ v)

  ended : Way → Decisions
  ended = C.ended

  module _ {A : Set} (m : Tree A) (k : A → Tree (Val τ)) (link : observe τ (f γ) ≡ (m >>=ᵀ k)) where
    private module L = Linked δ m k link {v}

    in-two : Way ≅ Dependent δ m k v
    in-two = flip≅ C.answers≅ ∘≅ L.sequenced

    -- The labels of the two parts have the source's labels as their least union.
    labels : (x : Way) → let a , p , q , _ = to in-two x in Least (final δ m p) (final δ (k a) q) (ended x)
    labels x = let d = from C.answers≅ x ; _ , p , q , _ = to L.sequenced d in
      least-≈ (final δ m p) (final δ (k _) q) {final δ (observe τ (f γ)) d} {ended x}
        (λ i → trans (C.same-end d i) (cong (λ y → decided i (ended y)) (to-from C.answers≅ x))) (L.sequenced-least d)

  -- The final decisions hold those of the demand on the variables and the source's own.
  private
    found : (δ : Decisions) (i : ID) (b : Bool) → (i , b) ∈ δ → decided i δ ≡ nothing → ⊥
    found [] i b () n
    found ((j , c) ∷ δ) i b m n with same-id i j
    ... | yes s = nothing≢just (trans (sym n) (subst (λ x → decided i ((x , c) ∷ δ) ≡ just c) s (decided-here i c δ)))
    found ((j , c) ∷ δ) i b (inl e)    n | no d = d (sym (cong fst e))
    found ((j , c) ∷ δ) i b (inr m)    n | no d = found δ i b m (trans (sym (decided-other i j c δ d)) n)

    first-just : {m n : Maybe Bool} {c : Bool} → m ≡ just c → first m n ≡ just c
    first-just refl = refl
    first-none : {m n : Maybe Bool} → m ≡ nothing → first m n ≡ n
    first-none refl = refl

  keeps-own : (x : Way) → Kept (choices t (snd (snd x))) (ended x)
  keeps-own x@(_ , _ , d) i b m = go (decided i (choices t d)) refl
    where
    go : (n : Maybe Bool) → decided i (choices t d) ≡ n → decided i (ended x) ≡ just b
    go nothing  e = ⊥-elim (found (choices t d) i b m e)
    go (just c) e = trans (lookup-merge i (choices t d) (C.asked x)) (trans (first-just e) (cong just (one-way t d i c b (entry i (choices t d) e) m)))

  keeps-asked : (x : Way) → Into (C.asked x) (ended x)
  keeps-asked x@(Δ , r , d) i b h = trans (lookup-merge i (choices t d) (C.asked x)) (go (decided i (choices t d)) refl)
    where
    go : (n : Maybe Bool) → decided i (choices t d) ≡ n → first (decided i (choices t d)) (decided i (C.asked x)) ≡ just b
    go nothing  e = trans (first-none e) h
    go (just c) e = ⊥-elim (nothing≢just (trans (sym (clear i a)) (trans (sym (final-outside δ (demandᴱ Γ γ Δ) r i λ o → foreign i (env-holds Γ i γ Δ o) a)) h)))
      where a = within-region t d i c (entry i (choices t d) e)

------------------------------------------------------------------------
-- 3. A match. The head is the one that the source derivation has met.

-- `m` is the part of a number that was demanded, and `h` the head that was found.
Meets : Decisions → Head → Natᵖ → Set
Meets ω nothing  zeroᵖ    = ⊤
Meets ω (just n) (sucᵖ m) = m ⊑ᴺ readᴺ ω n
Meets ω _        _        = ⊥

meets : (ω : Decisions) (t : Natᴸ) (h : Head) (m : Natᵖ) → follow ω (force t) ≡ just h → Some nat m → m ⊑ᴺ readᴺ ω t → Meets ω h m
meets ω zeroᴸ    h ⊥ᵖ       e () b
meets ω (sucᴸ n) h ⊥ᵖ       e () b
meets ω zeroᴸ    h zeroᵖ    e _ b = subst (λ h → Meets ω h zeroᵖ) (just-injective e) tt
meets ω zeroᴸ    h (sucᵖ m) e _ ()
meets ω (sucᴸ n) h zeroᵖ    e _ ()
meets ω (sucᴸ n) h (sucᵖ m) e _ b = subst (λ h → Meets ω h (sucᵖ m)) (just-injective e) b
meets ω failᴺ    h m        e _ _ = ⊥-elim (nothing≢just e)
meets ω (choiceᴺ i l r) h m e s b = go (decided i ω) e b
  where
  go : (n : Maybe Bool) → pick n nothing (follow ω (force l)) (follow ω (force r)) ≡ just h → m ⊑ᴺ pick n ⊥ᵖ (readᴺ ω l) (readᴺ ω r) → Meets ω h m
  go nothing      e b = ⊥-elim (nothing≢just e)
  go (just false) e b = meets ω l h m e s b
  go (just true)  e b = meets ω r h m e s b

module MatchLabelled {Γ : Ctx} {τ : Ty} {e : Exp Γ nat} {z : Exp Γ τ} {b : Exp (Γ ▸ nat ▸ τ) τ} {f : Envᴸ Γ → Lifted τ} {R : Region} (t : Tr Γ τ (rec e z b) f R)
  (δ : Decisions) (γ : Envᴸ Γ) (clear : Clear R δ) (foreign : Foreign Γ R γ) (v : Val τ) where

  open Labelled t δ γ clear foreign v public
  open Match (match-of t)

  scrutinised : Tree Head
  scrutinised = force (scrutinee γ)

  after-head : Head → Tree (Val τ)
  after-head h = observe τ (arm γ h)

  private
    the-link : observe τ (f γ) ≡ (scrutinised >>=ᵀ after-head)
    the-link = link (observe-asks τ) γ

  through-match : Way ≅ Dependent δ scrutinised after-head v
  through-match = in-two scrutinised after-head the-link

  match-labels : (x : Way) → let h , p , q , _ = to through-match x in Least (final δ scrutinised p) (final δ (after-head h) q) (ended x)
  match-labels = labels scrutinised after-head the-link

  -- How much of the scrutinee the source derivation demands, in all.
  source-part : Way → Natᵖ
  source-part (_ , _ , (_ , m) , _) = m

  -- It took the arm that the lifted program takes. Behind a successor its demand on
  -- the scrutinee may go on: the lifted program makes that demand in the arm.
  same-arm : (x : Way) → Meets (ended x) (fst (to through-match x)) (source-part x)
  same-arm x@(Δ , r , (_ , m) , d , _ , k , _) =
    meets ω (scrutinee γ) (fst y) m (followed δ ω scrutinised (fst (snd y)) (left-in (match-labels x))) (asked-some m k)
      (covers scrutineeᵗ ω γ d (holds (reads-env Γ ω γ Δ) (followed δ ω (demandᴱ Γ γ Δ) r (keeps-asked x)))
        (snd (matched t) (snd (snd x)) ω (keeps-own x)))
    where
    ω = ended x
    y = to through-match x
    asked-some : (m : Natᵖ) {w : RecYield Γ τ} {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set} → Recursion Γ τ Z S m w → Some nat m
    asked-some ⊥ᵖ       ()
    asked-some zeroᵖ    _ = tt
    asked-some (sucᵖ _) _ = tt

------------------------------------------------------------------------
-- 4. A closed program whose observation is that of a match, whatever binders and
-- calls are around it

module Closed {τ : Ty} {e : Exp ∅ τ} (f : Supply → Lifted τ) {R : Region} (t : Tr ∅ τ e (λ _ → f []) R)
  {A : Set} (m : Tree A) (k : A → Tree (Val τ)) (link : observe τ (f []) ≡ (m >>=ᵀ k)) (v : Val τ) where

  private module L = Labelled t [] tt (λ i _ → refl) (λ i ()) v

  -- `closed-correct` is the named translation, as every client uses it.
  yields-in-two : _yields_ {τ} e v ≅ Dependent [] m k v
  yields-in-two = closed-correct f t v ∘≅ Linked.sequenced [] m k link

  own-labels : _yields_ {τ} e v → Decisions
  own-labels = choices t

  yields-labels : (d : _yields_ {τ} e v) → let a , p , q , _ = to yields-in-two d in Least (final [] m p) (final [] (k a) q) (own-labels d)
  yields-labels d = let a , p , q , _ = to yields-in-two d in
    least-≈ (final [] m p) (final [] (k a) q) {own-labels d ++ []} {own-labels d}
      (λ i → trans (lookup-merge i (own-labels d) []) (nothing-more (decided i (own-labels d)))) (L.labels m k link (tt , refl , d))
    where
    nothing-more : (n : Maybe Bool) → first n nothing ≡ n
    nothing-more nothing  = refl
    nothing-more (just _) = refl
