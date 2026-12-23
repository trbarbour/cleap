{-# OPTIONS --safe --cubical-compatible #-}

-- Demand on the lifted side. `Run δ t` holds the ways of demanding something of
-- the lifted number `t` when the decisions `δ` have been made. It is the
-- counterpart of the judgement `ρ ⊢ e ⇓ _`, and like it stops at any depth.
-- `after` is what has been decided then, so a second demand on the same value
-- can start where the first one stopped: `merge` and `split` say that two demands
-- on one value are one demand, for the joint part. That is what sharing means.
module Link.Runs where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ; observeNat)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (Is-⊥; Is-zero; Is-suc; pred)
open import Meaning.Approximation
open import Meaning.Decisions using (Fitsᴺ; fits-⊥)

------------------------------------------------------------------------
-- What has been decided

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) a = f (g a)

false≢true : false ≡ true → ⊥
false≢true e = subst (λ { false → ⊤ ; true → ⊥ }) e tt

nothing≢just : {A : Set} {a : A} → nothing ≡ just a → ⊥
nothing≢just e = subst (λ { nothing → ⊤ ; (just _) → ⊥ }) e tt

sameID-refl : (i : ID) → sameID i i ≡ true
sameID-refl []          = refl
sameID-refl (false ∷ i) = sameID-refl i
sameID-refl (true ∷ i)  = sameID-refl i

sameID-true : (i j : ID) → sameID i j ≡ true → i ≡ j
sameID-true []          []          e = refl
sameID-true []          (_ ∷ _)     e = ⊥-elim (false≢true e)
sameID-true (false ∷ i) []          e = ⊥-elim (false≢true e)
sameID-true (true ∷ i)  []          e = ⊥-elim (false≢true e)
sameID-true (false ∷ i) (false ∷ j) e = cong (false ∷_) (sameID-true i j e)
sameID-true (false ∷ i) (true ∷ j)  e = ⊥-elim (false≢true e)
sameID-true (true ∷ i)  (false ∷ j) e = ⊥-elim (false≢true e)
sameID-true (true ∷ i)  (true ∷ j)  e = cong (true ∷_) (sameID-true i j e)

decided-here : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
decided-here i b δ with sameID i i | sameID-refl i
... | true  | _ = refl
... | false | e = ⊥-elim (false≢true e)

decided-other : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i ((j , b) ∷ δ) ≡ decided i δ
decided-other i j b δ n with sameID i j | sameID-true i j
... | true  | e = ⊥-elim (n (e refl))
... | false | _ = refl

-- `ω` keeps all that `δ` has decided.
Into : Decisions → Decisions → Set
Into δ ω = (i : ID) (b : Bool) → decided i δ ≡ just b → decided i ω ≡ just b

into-trans : (δ θ ω : Decisions) → Into δ θ → Into θ ω → Into δ ω
into-trans δ θ ω f g i b e = g i b (f i b e)

into-new : (δ : Decisions) (j : ID) (c : Bool) → decided j δ ≡ nothing → Into δ ((j , c) ∷ δ)
into-new δ j c n i b e = trans (decided-other i j c δ λ { refl → nothing≢just (trans (sym n) e) }) e

-- The identities in a lifted number, and `Into` for those alone.
infix 4 _inside_
_inside_ : ID → Natᴸ → Set
i inside zeroᴸ         = ⊥
i inside sucᴸ t        = i inside t
i inside choiceᴺ j l r = (i ≡ j) ⊎ ((i inside l) ⊎ (i inside r))
i inside failᴺ         = ⊥

IntoOn : Natᴸ → Decisions → Decisions → Set
IntoOn t δ ω = (i : ID) → i inside t → (b : Bool) → decided i δ ≡ just b → decided i ω ≡ just b

on : (t : Natᴸ) (δ ω : Decisions) → Into δ ω → IntoOn t δ ω
on t δ ω f i _ = f i

------------------------------------------------------------------------
-- Runs

Run  : Decisions → Natᴸ → Set
Run? : Decisions → Natᴸ → Set
RunC : Maybe Bool → Decisions → ID → Natᴸ → Natᴸ → Set
Run? δ t = ⊤ ⊎ Run δ t
Run δ zeroᴸ           = ⊤
Run δ (sucᴸ t)        = Run? δ t
Run δ (choiceᴺ i l r) = RunC (decided i δ) δ i l r
Run δ failᴺ           = ⊥
RunC (just false) δ i l r = Run δ l
RunC (just true)  δ i l r = Run δ r
RunC nothing      δ i l r = Run ((i , false) ∷ δ) l ⊎ Run ((i , true) ∷ δ) r

-- The part that was reached.
part  : (δ : Decisions) (t : Natᴸ) → Run δ t → Natᵖ
part? : (δ : Decisions) (t : Natᴸ) → Run? δ t → Natᵖ
partC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Natᴸ) → RunC m δ i l r → Natᵖ
part? δ t (inl _) = ⊥ᵖ
part? δ t (inr a) = part δ t a
part δ zeroᴸ           a = zeroᵖ
part δ (sucᴸ t)        a = sucᵖ (part? δ t a)
part δ (choiceᴺ i l r) a = partC (decided i δ) δ i l r a
partC (just false) δ i l r a       = part δ l a
partC (just true)  δ i l r a       = part δ r a
partC nothing      δ i l r (inl a) = part ((i , false) ∷ δ) l a
partC nothing      δ i l r (inr a) = part ((i , true) ∷ δ) r a

-- What has been decided when it was reached.
after  : (δ : Decisions) (t : Natᴸ) → Run δ t → Decisions
after? : (δ : Decisions) (t : Natᴸ) → Run? δ t → Decisions
afterC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Natᴸ) → RunC m δ i l r → Decisions
after? δ t (inl _) = δ
after? δ t (inr a) = after δ t a
after δ zeroᴸ           a = δ
after δ (sucᴸ t)        a = after? δ t a
after δ (choiceᴺ i l r) a = afterC (decided i δ) δ i l r a
afterC (just false) δ i l r a       = after δ l a
afterC (just true)  δ i l r a       = after δ r a
afterC nothing      δ i l r (inl a) = after ((i , false) ∷ δ) l a
afterC nothing      δ i l r (inr a) = after ((i , true) ∷ δ) r a

-- Something was reached.
part-some  : (δ : Decisions) (t : Natᴸ) (a : Run δ t) → Some nat (part δ t a)
part-someC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Natᴸ) (a : RunC m δ i l r) → Some nat (partC m δ i l r a)
part-some δ zeroᴸ           a = tt
part-some δ (sucᴸ t)        a = tt
part-some δ (choiceᴺ i l r) a = part-someC (decided i δ) δ i l r a
part-someC (just false) δ i l r a       = part-some δ l a
part-someC (just true)  δ i l r a       = part-some δ r a
part-someC nothing      δ i l r (inl a) = part-some _ l a
part-someC nothing      δ i l r (inr a) = part-some _ r a

-- A run takes back no decision.
keeps  : (δ : Decisions) (t : Natᴸ) (a : Run δ t) → Into δ (after δ t a)
keeps? : (δ : Decisions) (t : Natᴸ) (a : Run? δ t) → Into δ (after? δ t a)
keepsC : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Natᴸ) → decided i δ ≡ m
       → (a : RunC m δ i l r) → Into δ (afterC m δ i l r a)
keeps? δ t (inl _) i b e = e
keeps? δ t (inr a)       = keeps δ t a
keeps δ zeroᴸ           a i b e = e
keeps δ (sucᴸ t)        a       = keeps? δ t a
keeps δ (choiceᴺ i l r) a       = keepsC (decided i δ) δ i l r refl a
keepsC (just false) δ i l r e a       = keeps δ l a
keepsC (just true)  δ i l r e a       = keeps δ r a
keepsC nothing      δ i l r e (inl a) = into-trans δ ((i , false) ∷ δ) (after _ l a) (into-new δ i false e) (keeps _ l a)
keepsC nothing      δ i l r e (inr a) = into-trans δ ((i , true) ∷ δ) (after _ r a) (into-new δ i true e) (keeps _ r a)

-- The decision at an open choice is found afterwards.
took-left : (δ : Decisions) (i : ID) (l : Natᴸ) (a : Run ((i , false) ∷ δ) l) → decided i (after _ l a) ≡ just false
took-left δ i l a = keeps _ l a i false (decided-here i false δ)

took-right : (δ : Decisions) (i : ID) (r : Natᴸ) (a : Run ((i , true) ∷ δ) r) → decided i (after _ r a) ≡ just true
took-right δ i r a = keeps _ r a i true (decided-here i true δ)

-- Two runs whose decisions are kept by one `ω` can't have turned apart.
no-turn : {A : Set} {ω : Decisions} (i : ID) → decided i ω ≡ just false → decided i ω ≡ just true → A
no-turn i e f = ⊥-elim (false≢true (cong (λ { nothing → false ; (just b) → b }) (trans (sym e) f)))

------------------------------------------------------------------------
-- Runs with decisions kept by one `ω` reach parts of one value, and are equal
-- when they reach the same part. So a run is its part and its decisions.

-- A run of a choice is a run of the branch that it takes.
Took : (i : ID) (b : Bool) (t : Natᴸ) → Natᵖ → Decisions → Set
Took i b t p ω = Σ Decisions λ δ′ → Σ (Run δ′ t) λ a → (decided i (after δ′ t a) ≡ just b)
  × ((p ≡ part δ′ t a) × (ω ≡ after δ′ t a))

branch  : (δ : Decisions) (i : ID) (l r : Natᴸ) (a : Run δ (choiceᴺ i l r))
        → Took i false l (part δ (choiceᴺ i l r) a) (after δ (choiceᴺ i l r) a)
        ⊎ Took i true r (part δ (choiceᴺ i l r) a) (after δ (choiceᴺ i l r) a)
branch δ i l r a = go (decided i δ) refl a
  where
  go : (m : Maybe Bool) → decided i δ ≡ m → (a : RunC m δ i l r)
     → Took i false l (partC m δ i l r a) (afterC m δ i l r a) ⊎ Took i true r (partC m δ i l r a) (afterC m δ i l r a)
  go (just false) e a       = inl (δ , a , keeps δ l a i false e , refl , refl)
  go (just true)  e a       = inr (δ , a , keeps δ r a i true e , refl , refl)
  go nothing      e (inl a) = inl (_ , a , took-left δ i l a , refl , refl)
  go nothing      e (inr a) = inr (_ , a , took-right δ i r a , refl , refl)

fits≡ : {p p′ q q′ : Natᵖ} → p ≡ p′ → q ≡ q′ → Fitsᴺ p′ q′ → Fitsᴺ p q
fits≡ refl refl f = f

runs-fit  : (ω δ θ : Decisions) (t : Natᴸ) (a : Run δ t) (b : Run θ t)
          → Into (after δ t a) ω → Into (after θ t b) ω → Fitsᴺ (part δ t a) (part θ t b)
runs-fit? : (ω δ θ : Decisions) (t : Natᴸ) (a : Run? δ t) (b : Run? θ t)
          → Into (after? δ t a) ω → Into (after? θ t b) ω → Fitsᴺ (part? δ t a) (part? θ t b)
runs-fit? ω δ θ t (inl _) b       f g = tt
runs-fit? ω δ θ t (inr a) (inl _) f g = fits-⊥ (part δ t a)
runs-fit? ω δ θ t (inr a) (inr b) f g = runs-fit ω δ θ t a b f g
runs-fit ω δ θ zeroᴸ           a b f g = tt
runs-fit ω δ θ (sucᴸ t)        a b f g = runs-fit? ω δ θ t a b f g
runs-fit ω δ θ (choiceᴺ i l r) a b f g with branch δ i l r a | branch θ i l r b
... | inl (_ , a′ , _ , p , u) | inl (_ , b′ , _ , q , v) = fits≡ p q
        (runs-fit ω _ _ l a′ b′ (subst (λ x → Into x ω) u f) (subst (λ x → Into x ω) v g))
... | inr (_ , a′ , _ , p , u) | inr (_ , b′ , _ , q , v) = fits≡ p q
        (runs-fit ω _ _ r a′ b′ (subst (λ x → Into x ω) u f) (subst (λ x → Into x ω) v g))
... | inl (_ , a′ , s , p , u) | inr (_ , b′ , t , q , v) =
        no-turn {ω = ω} i (f i false (trans (cong (decided i) u) s)) (g i true (trans (cong (decided i) v) t))
... | inr (_ , a′ , s , p , u) | inl (_ , b′ , t , q , v) =
        no-turn {ω = ω} i (g i false (trans (cong (decided i) v) t)) (f i true (trans (cong (decided i) u) s))

run-once  : (ω δ : Decisions) (t : Natᴸ) (a b : Run δ t)
          → IntoOn t (after δ t a) ω → IntoOn t (after δ t b) ω → part δ t a ≡ part δ t b → a ≡ b
run-once? : (ω δ : Decisions) (t : Natᴸ) (a b : Run? δ t)
          → IntoOn t (after? δ t a) ω → IntoOn t (after? δ t b) ω → part? δ t a ≡ part? δ t b → a ≡ b
run-onceC : (m : Maybe Bool) (ω δ : Decisions) (i : ID) (l r : Natᴸ) (a b : RunC m δ i l r)
          → IntoOn (choiceᴺ i l r) (afterC m δ i l r a) ω → IntoOn (choiceᴺ i l r) (afterC m δ i l r b) ω → partC m δ i l r a ≡ partC m δ i l r b → a ≡ b
run-once? ω δ t (inl _) (inl _) f g e = refl
run-once? ω δ t (inl _) (inr b) f g e = ⊥-elim (subst (Some nat) (sym e) (part-some δ t b))
run-once? ω δ t (inr a) (inl _) f g e = ⊥-elim (subst (Some nat) e (part-some δ t a))
run-once? ω δ t (inr a) (inr b) f g e = cong inr (run-once ω δ t a b f g e)
run-once ω δ zeroᴸ           a b f g e = refl
run-once ω δ (sucᴸ t)        a b f g e = run-once? ω δ t a b f g (cong (λ { (sucᵖ p) → p ; p → p }) e)
run-once ω δ (choiceᴺ i l r) a b f g e = run-onceC (decided i δ) ω δ i l r a b f g e
run-onceC (just false) ω δ i l r a b f g e = run-once ω δ l a b (λ j → f j ∘ inr ∘ inl) (λ j → g j ∘ inr ∘ inl) e
run-onceC (just true)  ω δ i l r a b f g e = run-once ω δ r a b (λ j → f j ∘ inr ∘ inr) (λ j → g j ∘ inr ∘ inr) e
run-onceC nothing ω δ i l r (inl a) (inl b) f g e = cong inl (run-once ω _ l a b (λ j → f j ∘ inr ∘ inl) (λ j → g j ∘ inr ∘ inl) e)
run-onceC nothing ω δ i l r (inr a) (inr b) f g e = cong inr (run-once ω _ r a b (λ j → f j ∘ inr ∘ inr) (λ j → g j ∘ inr ∘ inr) e)
run-onceC nothing ω δ i l r (inl a) (inr b) f g e =
  no-turn {ω = ω} i (f i (inl refl) false (took-left δ i l a)) (g i (inl refl) true (took-right δ i r b))
run-onceC nothing ω δ i l r (inr a) (inl b) f g e =
  no-turn {ω = ω} i (g i (inl refl) false (took-left δ i l b)) (f i (inl refl) true (took-right δ i r a))

------------------------------------------------------------------------
-- `Reach δ t p ω`: the runs that reach `p` with the decisions `ω`. There is at
-- most one.

Reach Reach? : Decisions → Natᴸ → Natᵖ → Decisions → Set
Reach  δ t p ω = Σ (Run δ t)  λ a → (part δ t a ≡ p) × (after δ t a ≡ ω)
Reach? δ t p ω = Σ (Run? δ t) λ a → (part? δ t a ≡ p) × (after? δ t a ≡ ω)

same-id : (i j : ID) → Dec (i ≡ j)
same-id []          []          = yes refl
same-id []          (_ ∷ _)     = no λ e → subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt
same-id (_ ∷ _)     []          = no λ e → subst (λ { [] → ⊥ ; (_ ∷ _) → ⊤ }) e tt
same-id (b ∷ i)     (c ∷ j) with bits b c | same-id i j
  where
  bits : Discrete Bool
  bits false false = yes refl
  bits false true  = no false≢true
  bits true  false = no (false≢true ∘ sym)
  bits true  true  = yes refl
... | yes refl | yes refl = yes refl
... | no n     | _        = no λ e → n (cong (λ { [] → b ; (x ∷ _) → x }) e)
... | yes _    | no n     = no λ e → n (cong (λ { [] → i ; (_ ∷ x) → x }) e)

skip : (δ : Decisions) (t : Natᴸ) → Reach? δ t ⊥ᵖ δ
skip δ t = inl tt , refl , refl

go-on : (δ : Decisions) (t : Natᴸ) {p : Natᵖ} {ω : Decisions} → Reach δ t p ω → Reach? δ t p ω
go-on δ t (a , e , f) = inr a , e , f

-- A choice that has been decided is its branch, and an open one has both.
pick : Bool → Natᴸ → Natᴸ → Natᴸ
pick false l r = l
pick true  l r = r

follow : (δ : Decisions) (i : ID) (l r : Natᴸ) (b : Bool) → decided i δ ≡ just b
       → {p : Natᵖ} {ω : Decisions} → Reach δ (choiceᴺ i l r) p ω → Reach δ (pick b l r) p ω
follow δ i l r b e {p} {ω} = go (decided i δ) b e
  where
  go : (m : Maybe Bool) (b : Bool) → m ≡ just b
     → Σ (RunC m δ i l r) (λ a → (partC m δ i l r a ≡ p) × (afterC m δ i l r a ≡ ω)) → Reach δ (pick b l r) p ω
  go (just false) false e x = x
  go (just true)  true  e x = x
  go (just false) true  e x = ⊥-elim (false≢true (cong (λ { nothing → false ; (just b) → b }) e))
  go (just true)  false e x = ⊥-elim (false≢true (cong (λ { nothing → false ; (just b) → b }) (sym e)))
  go nothing      b     e x = ⊥-elim (nothing≢just e)

enter : (δ : Decisions) (i : ID) (l r : Natᴸ) (b : Bool) → decided i δ ≡ just b
      → {p : Natᵖ} {ω : Decisions} → Reach δ (pick b l r) p ω → Reach δ (choiceᴺ i l r) p ω
enter δ i l r b e {p} {ω} = go (decided i δ) b e
  where
  go : (m : Maybe Bool) (b : Bool) → m ≡ just b
     → Reach δ (pick b l r) p ω → Σ (RunC m δ i l r) (λ a → (partC m δ i l r a ≡ p) × (afterC m δ i l r a ≡ ω))
  go (just false) false e x = x
  go (just true)  true  e x = x
  go (just false) true  e x = ⊥-elim (false≢true (cong (λ { nothing → false ; (just b) → b }) e))
  go (just true)  false e x = ⊥-elim (false≢true (cong (λ { nothing → false ; (just b) → b }) (sym e)))
  go nothing      b     e x = ⊥-elim (nothing≢just e)

choose : (δ : Decisions) (i : ID) (l r : Natᴸ) (b : Bool) → decided i δ ≡ nothing
       → {p : Natᵖ} {ω : Decisions} → Reach ((i , b) ∷ δ) (pick b l r) p ω → Reach δ (choiceᴺ i l r) p ω
choose δ i l r b e {p} {ω} = go (decided i δ) b e
  where
  go : (m : Maybe Bool) (b : Bool) → m ≡ nothing
     → Reach ((i , b) ∷ δ) (pick b l r) p ω → Σ (RunC m δ i l r) (λ a → (partC m δ i l r a ≡ p) × (afterC m δ i l r a ≡ ω))
  go nothing  false e (a , f) = inl a , f
  go nothing  true  e (a , f) = inr a , f
  go (just _) b     e x       = ⊥-elim (nothing≢just (sym e))

-- Every run of a choice came about in one of these ways.
data Way (δ : Decisions) (i : ID) (l r : Natᴸ) (p : Natᵖ) (ω : Decisions) : Set where
  old : (b : Bool) → decided i δ ≡ just b → Reach δ (pick b l r) p ω → Way δ i l r p ω
  new : (b : Bool) → decided i δ ≡ nothing → Reach ((i , b) ∷ δ) (pick b l r) p ω → Way δ i l r p ω

way : (δ : Decisions) (i : ID) (l r : Natᴸ) {p : Natᵖ} {ω : Decisions} → Reach δ (choiceᴺ i l r) p ω → Way δ i l r p ω
way δ i l r {p} {ω} = go (decided i δ) refl
  where
  go : (m : Maybe Bool) → decided i δ ≡ m
     → Σ (RunC m δ i l r) (λ a → (partC m δ i l r a ≡ p) × (afterC m δ i l r a ≡ ω)) → Way δ i l r p ω
  go (just false) e x           = old false e x
  go (just true)  e x           = old true e x
  go nothing      e (inl a , f) = new false e (a , f)
  go nothing      e (inr a , f) = new true e (a , f)

------------------------------------------------------------------------
-- Two demands on one value are one demand

-- `r` is the joint demand of `p` and `q`.
Joined : Natᵖ → Natᵖ → Natᵖ → Set
Joined p q r = (p ⊑ᴺ r) × ((q ⊑ᴺ r) × (joinᴺ p q ≡ r))

join-⊥ : (p : Natᵖ) → joinᴺ p ⊥ᵖ ≡ p
join-⊥ ⊥ᵖ       = refl
join-⊥ zeroᵖ    = refl
join-⊥ (sucᵖ p) = refl

Twice Once : Decisions → Natᴸ → Natᵖ → Natᵖ → Decisions → Set
Twice δ t p q ω = Σ Decisions λ θ → Reach? δ t p θ × Reach? θ t q ω
Once  δ t p q ω = Σ Natᵖ λ r → Reach? δ t r ω × Joined p q r

merge  : (δ θ ω : Decisions) (t : Natᴸ) (p q : Natᵖ) → Reach δ t p θ → Reach θ t q ω
       → Σ Natᵖ λ r → Reach δ t r ω × Joined p q r
merge? : (δ θ ω : Decisions) (t : Natᴸ) (p q : Natᵖ) → Reach? δ t p θ → Reach? θ t q ω → Once δ t p q ω
merge? δ θ ω t p q (inl _ , refl , refl) b = q , b , tt , reflᴺ q , refl
merge? δ θ ω t p q (inr a , e) (inl _ , refl , refl) = p , (inr a , e) , reflᴺ p , tt , join-⊥ p
merge? δ θ ω t p q (inr a , e) (inr b , f) with merge δ θ ω t p q (a , e) (b , f)
... | r , c , j = r , go-on δ t c , j
merge δ θ ω failᴺ p q (() , _) b
merge δ θ ω zeroᴸ p q (_ , refl , refl) (_ , refl , refl) = zeroᵖ , (tt , refl , refl) , tt , tt , refl
merge δ θ ω (sucᴸ t) p q (a , refl , e) (b , refl , f) with merge? δ θ ω t _ _ (a , refl , e) (b , refl , f)
... | r , (c , g , h) , (x , y , j) = sucᵖ r , (c , cong sucᵖ g , h) , x , y , cong sucᵖ j
merge δ θ ω (choiceᴺ i l r) p q a b = go (way δ i l r a)
  where
  kept : (δ : Decisions) (t : Natᴸ) (c : Bool) → decided i δ ≡ just c → Reach δ t p θ → decided i θ ≡ just c
  kept δ t c e (a , _ , f) = subst (λ x → decided i x ≡ just c) f (keeps δ t a i c e)
  go : Way δ i l r p θ → Σ Natᵖ λ s → Reach δ (choiceᴺ i l r) s ω × Joined p q s
  go (old false e a) with merge δ θ ω l p q a (follow θ i l r false (kept δ l false e a) b)
  ... | s , c , j = s , enter δ i l r false e c , j
  go (old true e a) with merge δ θ ω r p q a (follow θ i l r true (kept δ r true e a) b)
  ... | s , c , j = s , enter δ i l r true e c , j
  go (new false e a) with merge ((i , false) ∷ δ) θ ω l p q a (follow θ i l r false (kept _ l false (decided-here i false δ) a) b)
  ... | s , c , j = s , choose δ i l r false e c , j
  go (new true e a) with merge ((i , true) ∷ δ) θ ω r p q a (follow θ i l r true (kept _ r true (decided-here i true δ) a) b)
  ... | s , c , j = s , choose δ i l r true e c , j

split  : (δ ω : Decisions) (t : Natᴸ) (p q r : Natᵖ) → Some nat p → Some nat q → Joined p q r → Reach δ t r ω
       → Σ Decisions λ θ → Reach δ t p θ × Reach θ t q ω
split? : (δ ω : Decisions) (t : Natᴸ) (p q r : Natᵖ) → Joined p q r → Reach? δ t r ω → Twice δ t p q ω
split? δ ω t p q r j c with some? nat p | some? nat q
split? δ ω t p q r (_ , _ , refl) c | inl refl | _ = δ , skip δ t , c
split? δ ω t p q r (_ , _ , j) (c , e , f) | inr s | inl refl = ω , (c , trans e (trans (sym j) (join-⊥ p)) , f) , skip ω t
split? δ ω t p q r j (inr c , e) | inr s | inr s′ with split δ ω t p q r s s′ j (c , e)
... | θ , a , b = θ , go-on δ t a , go-on θ t b
split? δ ω t (sucᵖ _) q r (() , _) (inl _ , refl , f) | inr s | inr s′
split? δ ω t zeroᵖ q r (() , _) (inl _ , refl , f) | inr s | inr s′
split δ ω failᴺ p q r s s′ j (() , _)
split δ ω zeroᴸ    ⊥ᵖ       q        r () s′ j c
split δ ω zeroᴸ    zeroᵖ    ⊥ᵖ       r s () j c
split δ ω (sucᴸ t) ⊥ᵖ       q        r () s′ j c
split δ ω (sucᴸ t) (sucᵖ p) ⊥ᵖ       r s () j c
split δ ω zeroᴸ zeroᵖ    zeroᵖ    r s s′ j c = δ , (tt , refl , refl) , (tt , refl , snd (snd c))
split δ ω zeroᴸ zeroᵖ    (sucᵖ q) r s s′ (_ , () , _) (_ , refl , _)
split δ ω zeroᴸ (sucᵖ p) q        r s s′ (() , _) (_ , refl , _)
split δ ω (sucᴸ t) zeroᵖ    q        r s s′ (() , _) (_ , refl , _)
split δ ω (sucᴸ t) (sucᵖ p) zeroᵖ    r s s′ (_ , () , _) (_ , refl , _)
split δ ω (sucᴸ t) (sucᵖ p) (sucᵖ q) r s s′ (x , y , j) (c , refl , f)
  with split? δ ω t p q _ (x , y , cong (λ { (sucᵖ p) → p ; p → p }) j) (c , refl , f)
... | θ , (a , e , g) , (b , e′ , g′) = θ , (a , cong sucᵖ e , g) , (b , cong sucᵖ e′ , g′)
split δ ω (choiceᴺ i l r) p q m s s′ j c = go (way δ i l r c)
  where
  kept : (δ θ : Decisions) (t : Natᴸ) (c : Bool) → decided i δ ≡ just c → Reach δ t p θ → decided i θ ≡ just c
  kept δ θ t c e (a , _ , f) = subst (λ x → decided i x ≡ just c) f (keeps δ t a i c e)
  go : Way δ i l r m ω → Σ Decisions λ θ → Reach δ (choiceᴺ i l r) p θ × Reach θ (choiceᴺ i l r) q ω
  go (old false e c) with split δ ω l p q m s s′ j c
  ... | θ , a , b = θ , enter δ i l r false e a , enter θ i l r false (kept δ θ l false e a) b
  go (old true e c) with split δ ω r p q m s s′ j c
  ... | θ , a , b = θ , enter δ i l r true e a , enter θ i l r true (kept δ θ r true e a) b
  go (new false e c) with split _ ω l p q m s s′ j c
  ... | θ , a , b = θ , choose δ i l r false e a , enter θ i l r false (kept _ θ l false (decided-here i false δ) a) b
  go (new true e c) with split _ ω r p q m s s′ j c
  ... | θ , a , b = θ , choose δ i l r true e a , enter θ i l r true (kept _ θ r true (decided-here i true δ) a) b

------------------------------------------------------------------------
-- As a correspondence, for each joint outcome

decisions-eq : Discrete Decisions
decisions-eq []            []            = yes refl
decisions-eq []            (_ ∷ _)       = no λ e → subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt
decisions-eq (_ ∷ _)       []            = no λ e → subst (λ { [] → ⊥ ; (_ ∷ _) → ⊤ }) e tt
decisions-eq ((i , b) ∷ δ) ((j , c) ∷ ω) with same-id (b ∷ i) (c ∷ j) | decisions-eq δ ω
... | yes e | yes refl = yes (cong (λ { [] → (i , b) ∷ δ ; (b ∷ i) → (i , b) ∷ δ }) e)
... | no n  | _        = no λ e → n (cong (λ { [] → b ∷ i ; ((i , b) ∷ _) → b ∷ i }) e)
... | yes _ | no n     = no λ e → n (cong (λ { [] → δ ; (_ ∷ x) → x }) e)

-- Two outcomes with one run are one outcome.
reach≡ : (δ : Decisions) (t : Natᴸ) {p : Natᵖ} (x y : Σ Decisions (Reach? δ t p)) → fst (snd x) ≡ fst (snd y) → x ≡ y
reach≡ δ t (_ , a , e , refl) (_ , .a , f , refl) refl = cong (λ e → _ , a , e , refl) (part-unique nat e f)

reach-once : (δ : Decisions) (t : Natᴸ) {p : Natᵖ} (x y : Σ Decisions (Reach? δ t p)) (ω : Decisions)
           → IntoOn t (fst x) ω → IntoOn t (fst y) ω → x ≡ y
reach-once δ t x@(_ , a , e , f) y@(_ , b , g , h) ω i j =
  reach≡ δ t x y (run-once? ω δ t a b (subst (λ z → IntoOn t z ω) (sym f) i) (subst (λ z → IntoOn t z ω) (sym h) j) (trans e (sym g)))

reach-prop : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) (ω : Decisions) → Prop (Reach? δ t p ω)
reach-prop δ t p ω (a , e , f) (b , g , h) = go
  (run-once? ω δ t a b (on t (after? δ t a) ω (subst (λ z → Into z ω) (sym f) λ _ _ e → e)) (on t (after? δ t b) ω (subst (λ z → Into z ω) (sym h) λ _ _ e → e))
    (trans e (sym g))) e g f h
  where
  go : {a b : Run? δ t} → a ≡ b → (e : part? δ t a ≡ p) (g : part? δ t b ≡ p) (f : after? δ t a ≡ ω) (h : after? δ t b ≡ ω)
     → _≡_ {A = Reach? δ t p ω} (a , e , f) (b , g , h)
  go refl e g f h = cong (_ ,_) (pair≡ (part-unique nat e g) (unique decisions-eq f h))

reach-keeps : (δ : Decisions) (t : Natᴸ) {p : Natᵖ} {ω : Decisions} → Reach? δ t p ω → Into δ ω
reach-keeps δ t (a , _ , f) = subst (Into δ) f (keeps? δ t a)

-- One demand and then one on another value: the first is fixed by the end.
then-prop : (δ ω : Decisions) (t u : Natᴸ) (p q : Natᵖ) → Prop (Σ Decisions λ θ → Reach? δ t p θ × Reach? θ u q ω)
then-prop δ ω t u p q (θ , a , b) (θ′ , a′ , b′) =
  go (reach-once δ t (θ , a) (θ′ , a′) ω (on t θ ω (reach-keeps θ u b)) (on t θ′ ω (reach-keeps θ′ u b′))) b b′
  where
  go : {x y : Σ Decisions (Reach? δ t p)} → x ≡ y → (b : Reach? (fst x) u q ω) (b′ : Reach? (fst y) u q ω)
     → _≡_ {A = Σ Decisions λ θ → Reach? δ t p θ × Reach? θ u q ω} (fst x , snd x , b) (fst y , snd y , b′)
  go {θ , a} refl b b′ = cong (λ b → θ , a , b) (reach-prop θ u q ω b b′)

joined-prop : (p q r : Natᵖ) → Prop (Joined p q r)
joined-prop p q r (x , y , e) (x′ , y′ , e′) = pair≡ (atMostᴺ-prop p r x x′) (pair≡ (atMostᴺ-prop q r y y′) (part-unique nat e e′))

once-prop : (δ ω : Decisions) (t : Natᴸ) (p q : Natᵖ) → Prop (Once δ t p q ω)
once-prop δ ω t p q (r , a , j) (r′ , a′ , j′) = go (trans (sym (snd (snd j))) (snd (snd j′))) a j a′ j′
  where
  go : {r r′ : Natᵖ} → r ≡ r′ → (a : Reach? δ t r ω) (j : Joined p q r) (a′ : Reach? δ t r′ ω) (j′ : Joined p q r′)
     → _≡_ {A = Once δ t p q ω} (r , a , j) (r′ , a′ , j′)
  go refl a j a′ j′ = cong (_ ,_) (pair≡ (reach-prop δ t _ ω a a′) (joined-prop p q _ j j′))

shared-demand : (δ ω : Decisions) (t : Natᴸ) (p q : Natᵖ) → Twice δ t p q ω ≅ Once δ t p q ω
shared-demand δ ω t p q = by-prop (then-prop δ ω t t p q) (once-prop δ ω t p q)
  (λ { (θ , a , b) → merge? δ θ ω t p q a b }) (λ { (r , c , j) → split? δ ω t p q r j c })

------------------------------------------------------------------------
-- What other values have decided doesn't matter

Agree : Natᴸ → Decisions → Decisions → Set
Agree t δ θ = (i : ID) → i inside t → decided i δ ≡ decided i θ

agree-new : (i j : ID) (b : Bool) (δ θ : Decisions) → decided i δ ≡ decided i θ → decided i ((j , b) ∷ δ) ≡ decided i ((j , b) ∷ θ)
agree-new i j b δ θ e with sameID i j
... | true  = refl
... | false = e

carry : (δ θ ω : Decisions) (t : Natᴸ) (p : Natᵖ) → Agree t δ θ → Reach δ t p ω
      → Σ Decisions λ ω′ → Reach θ t p ω′ × ((i : ID) → decided i δ ≡ decided i θ → decided i ω ≡ decided i ω′)
carry? : (δ θ ω : Decisions) (t : Natᴸ) (p : Natᵖ) → Agree t δ θ → Reach? δ t p ω
       → Σ Decisions λ ω′ → Reach? θ t p ω′ × ((i : ID) → decided i δ ≡ decided i θ → decided i ω ≡ decided i ω′)
carry? δ θ ω t p g (inl _ , e , refl) = θ , (inl tt , e , refl) , λ i e → e
carry? δ θ ω t p g (inr a , e) with carry δ θ ω t p g (a , e)
... | ω′ , b , h = ω′ , go-on θ t b , h
carry δ θ ω failᴺ p g (() , _)
carry δ θ ω zeroᴸ p g (_ , e , refl) = θ , (tt , e , refl) , λ i e → e
carry δ θ ω (sucᴸ t) p g (a , e , f) with carry? δ θ ω t _ g (a , refl , f)
... | ω′ , (b , e′ , f′) , h = ω′ , (b , trans (cong sucᵖ e′) e , f′) , h
carry δ θ ω (choiceᴺ i l r) p g a = go (way δ i l r a)
  where
  inˡ : {j : ID} → j inside l → j inside choiceᴺ i l r
  inˡ o = inr (inl o)
  inʳ : {j : ID} → j inside r → j inside choiceᴺ i l r
  inʳ o = inr (inr o)
  e₀ : decided i δ ≡ decided i θ
  e₀ = g i (inl refl)
  go : Way δ i l r p ω → Σ Decisions λ ω′ → Reach θ (choiceᴺ i l r) p ω′ × ((i : ID) → decided i δ ≡ decided i θ → decided i ω ≡ decided i ω′)
  go (old false e a) with carry δ θ ω l p (λ j o → g j (inˡ o)) a
  ... | ω′ , b , h = ω′ , enter θ i l r false (trans (sym e₀) e) b , h
  go (old true e a) with carry δ θ ω r p (λ j o → g j (inʳ o)) a
  ... | ω′ , b , h = ω′ , enter θ i l r true (trans (sym e₀) e) b , h
  go (new false e a) with carry _ ((i , false) ∷ θ) ω l p (λ j o → agree-new j i false δ θ (g j (inˡ o))) a
  ... | ω′ , b , h = ω′ , choose θ i l r false (trans (sym e₀) e) b , λ j e → h j (agree-new j i false δ θ e)
  go (new true e a) with carry _ ((i , true) ∷ θ) ω r p (λ j o → agree-new j i true δ θ (g j (inʳ o))) a
  ... | ω′ , b , h = ω′ , choose θ i l r true (trans (sym e₀) e) b , λ j e → h j (agree-new j i true δ θ e)

-- A run decides only what its value holds.
outside : (δ ω : Decisions) (t : Natᴸ) (p : Natᵖ) → Reach? δ t p ω → (i : ID) → (i inside t → ⊥) → decided i ω ≡ decided i δ
outside δ ω t p (inl _ , _ , refl) i n = refl
outside δ ω zeroᴸ p (inr _ , _ , refl) i n = refl
outside δ ω failᴺ p (inr () , _) i n
outside δ ω (sucᴸ t) p (inr a , _ , f) i n = outside δ ω t _ (a , refl , f) i n
outside δ ω (choiceᴺ j l r) p (inr a , e) i n = go (way δ j l r (a , e))
  where
  go : Way δ j l r p ω → decided i ω ≡ decided i δ
  go (old false _ (a , e)) = outside δ ω l p (inr a , e) i (n ∘ inr ∘ inl)
  go (old true  _ (a , e)) = outside δ ω r p (inr a , e) i (n ∘ inr ∘ inr)
  go (new false _ (a , e)) = trans (outside _ ω l p (inr a , e) i (n ∘ inr ∘ inl)) (decided-other i j false δ (n ∘ inl))
  go (new true  _ (a , e)) = trans (outside _ ω r p (inr a , e) i (n ∘ inr ∘ inr)) (decided-other i j true δ (n ∘ inl))

Starts Starts? : Decisions → Natᴸ → Natᵖ → Set
Starts  δ t p = Σ Decisions (Reach δ t p)
Starts? δ t p = Σ Decisions (Reach? δ t p)

elsewhere : (δ θ : Decisions) (t : Natᴸ) (p : Natᵖ) → Agree t δ θ → Starts? δ t p ≅ Starts? θ t p
elsewhere δ θ t p g = iso (move δ θ g) (move θ δ back) (returns δ θ g back) (returns θ δ back g)
  where
  back : Agree t θ δ
  back i o = sym (g i o)
  move : (δ θ : Decisions) → Agree t δ θ → Starts? δ t p → Starts? θ t p
  move δ θ g (ω , a) = fst (carry? δ θ ω t p g a) , fst (snd (carry? δ θ ω t p g a))
  returns : (δ θ : Decisions) (g : Agree t δ θ) (h : Agree t θ δ) (x : Starts? δ t p) → move θ δ h (move δ θ g x) ≡ x
  returns δ θ g h (ω , a) with carry? δ θ ω t p g a
  ... | ω′ , b , same with carry? θ δ ω′ t p h b
  ...   | ω″ , c , same′ = reach-once δ t (ω″ , c) (ω , a) ω
    (λ i o b e → trans (trans (same i (g i o)) (same′ i (h i o))) e) (λ i o b e → e)

------------------------------------------------------------------------
-- Observing a number is demanding all of it

>>=-assoc : {A B C : Set} (δ : Decisions) (t : Tree A) (f : A → Tree B) (k : B → Tree C) (v : C)
          → Derivation δ ((t >>=ᵀ f) >>=ᵀ k) v ≅ Derivation δ (t >>=ᵀ λ x → f x >>=ᵀ k) v
>>=-assoc δ (ret a) f k v = id≅
>>=-assoc δ fail    f k v = id≅
>>=-assoc {A} {B} {C} δ (choice i l r) f k v = go (decided i δ)
  where
  go : (m : Maybe Bool) → DerivationC m δ i ((l >>=ᵀ f) >>=ᵀ k) ((r >>=ᵀ f) >>=ᵀ k) v
                        ≅ DerivationC m δ i (l >>=ᵀ λ x → f x >>=ᵀ k) (r >>=ᵀ λ x → f x >>=ᵀ k) v
  go (just false) = >>=-assoc δ l f k v
  go (just true)  = >>=-assoc δ r f k v
  go nothing      = >>=-assoc _ l f k v ⊎≅ >>=-assoc _ r f k v

-- The answers of an observation that goes on with `k`.
Observed : {V : Set} → Decisions → Natᴸ → (Nat → Tree V) → V → Set
Observed δ t k v = Σ Nat λ n → Σ Decisions λ ω → Reach δ t (wholeᴺ n) ω × Derivation ω (k n) v

observed : {V : Set} (δ : Decisions) (t : Natᴸ) (k : Nat → Tree V) (v : V)
         → Derivation δ (observeNat t >>=ᵀ k) v ≅ Observed δ t k v
observed {V} δ zeroᴸ k v = iso
  (λ d → zero , δ , (tt , refl , refl) , d)
  (λ { (zero , _ , (_ , _ , refl) , d) → d ; (suc n , _ , (_ , e , _) , _) → ⊥-elim (subst Is-zero e tt) })
  (λ _ → refl)
  (λ { (zero , _ , (_ , e , refl) , d) → cong (λ e → zero , δ , (tt , e , refl) , d) (part-unique nat refl e)
     ; (suc n , _ , (_ , e , _) , _) → ⊥-elim (subst Is-zero e tt) })
observed {V} δ (sucᴸ t) k v = >>=-assoc δ (observeNat t) (λ x → ret (suc x)) k v ∘≅ observed δ t (λ n → k (suc n)) v ∘≅ iso up down down-up up-down
  where
  up : Observed δ t (λ n → k (suc n)) v → Observed δ (sucᴸ t) k v
  up (n , ω , (a , e , f) , d) = suc n , ω , (inr a , cong sucᵖ e , f) , d
  down : Observed δ (sucᴸ t) k v → Observed δ t (λ n → k (suc n)) v
  down (zero  , ω , (_ , e , _) , d) = ⊥-elim (subst Is-suc e tt)
  down (suc n , ω , (inl _ , e , f) , d) = ⊥-elim (not-⊥ n (cong pred e))
    where
    not-⊥ : (n : Nat) → ⊥ᵖ ≡ wholeᴺ n → ⊥
    not-⊥ zero    e = subst Is-⊥ e tt
    not-⊥ (suc n) e = subst Is-⊥ e tt
  down (suc n , ω , (inr a , e , f) , d) = n , ω , (a , cong pred e , f) , d
  down-up : (x : _) → down (up x) ≡ x
  down-up (n , ω , (a , e , f) , d) = cong (λ e → n , ω , (a , e , f) , d) (part-unique nat _ e)
  up-down : (x : _) → up (down x) ≡ x
  up-down (zero  , ω , (_ , e , _) , d) = ⊥-elim (subst Is-suc e tt)
  up-down (suc zero    , ω , (inl _ , e , f) , d) = ⊥-elim (subst Is-⊥ (cong pred e) tt)
  up-down (suc (suc n) , ω , (inl _ , e , f) , d) = ⊥-elim (subst Is-⊥ (cong pred e) tt)
  up-down (suc n , ω , (inr a , e , f) , d) = cong (λ e → suc n , ω , (inr a , e , f) , d) (part-unique nat _ e)
observed {V} δ (choiceᴺ i l r) k v = go (decided i δ)
  where
  go : (m : Maybe Bool) → DerivationC m δ i (observeNat l >>=ᵀ k) (observeNat r >>=ᵀ k) v
     ≅ Σ Nat λ n → Σ Decisions λ ω → Σ (RunC m δ i l r) (λ a → (partC m δ i l r a ≡ wholeᴺ n) × (afterC m δ i l r a ≡ ω)) × Derivation ω (k n) v
  go (just false) = observed δ l k v
  go (just true)  = observed δ r k v
  go nothing      = (observed _ l k v ⊎≅ observed _ r k v) ∘≅ iso
    (λ { (inl (n , ω , (a , e) , d)) → n , ω , (inl a , e) , d ; (inr (n , ω , (a , e) , d)) → n , ω , (inr a , e) , d })
    (λ { (n , ω , (inl a , e) , d) → inl (n , ω , (a , e) , d) ; (n , ω , (inr a , e) , d) → inr (n , ω , (a , e) , d) })
    (λ { (inl _) → refl ; (inr _) → refl })
    (λ { (n , ω , (inl a , e) , d) → refl ; (n , ω , (inr a , e) , d) → refl })
observed {V} δ failᴺ k v = iso (λ ()) (λ { (_ , _ , (() , _) , _) }) (λ ()) (λ { (_ , _ , (() , _) , _) })
