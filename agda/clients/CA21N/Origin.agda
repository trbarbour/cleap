{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21N, where the keys of a translated program come from. `loud e` says that `e` can make
-- a choice of its own, and `uses e` which variables can reach its result. Both read the source
-- term alone. The theorem holds for every program that translates `e`, by Link.Translate: a key
-- of its value lies in the region of the translation, or in the value of a variable that is used.
module CA21N.Origin where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate

------------------------------------------------------------------------
-- Which variables

infixr 5 _or_
_or_ : Bool → Bool → Bool
true  or _ = true
false or b = b

Flags : Ctx → Set
Flags ∅       = ⊤
Flags (Γ ▸ τ) = Flags Γ × Bool

no-flag : (Γ : Ctx) → Flags Γ
no-flag ∅       = tt
no-flag (Γ ▸ τ) = no-flag Γ , false

this-flag : ∀ {Γ τ} → Var Γ τ → Flags Γ
this-flag (here {Γ}) = no-flag Γ , true
this-flag (there x)  = this-flag x , false

both-flags : (Γ : Ctx) → Flags Γ → Flags Γ → Flags Γ
both-flags ∅       _        _        = tt
both-flags (Γ ▸ τ) (fs , b) (gs , c) = both-flags Γ fs gs , (b or c)

if-used : (Γ : Ctx) → Bool → Flags Γ → Flags Γ
if-used Γ true  fs = fs
if-used Γ false fs = no-flag Γ

-- A binding or an argument that the rest doesn't use brings nothing.
uses  : ∀ {Γ τ} → Exp Γ τ → Flags Γ
uses* : ∀ {Γ Φ} → Args Γ Φ → Flags Φ → Flags Γ
uses {Γ} (var x)     = this-flag x
uses {Γ} zeroᵉ       = no-flag Γ
uses {Γ} (sucᵉ e)    = uses e
uses {Γ} (pairᵉ a b) = both-flags Γ (uses a) (uses b)
uses {Γ} (a ⁇ᵉ b)    = both-flags Γ (uses a) (uses b)
uses {Γ} failᵉ       = no-flag Γ
uses {Γ} (bindᵉ a b) = both-flags Γ (if-used Γ (snd (uses b)) (uses a)) (fst (uses b))
uses {Γ} (call c as) = uses* as (uses c)
uses {Γ} (rec e z b) = both-flags Γ (uses e) (both-flags Γ (uses z) (fst (fst (uses b))))
uses* {Γ} ε        fs       = no-flag Γ
uses* {Γ} (as ▹ a) (fs , b) = both-flags Γ (uses* as fs) (if-used Γ b (uses a))

if-loud : Bool → Bool → Bool
if-loud true  l = l
if-loud false l = false

loud  : ∀ {Γ τ} → Exp Γ τ → Bool
loud* : ∀ {Γ Φ} → Args Γ Φ → Flags Φ → Bool
loud (var x)     = false
loud zeroᵉ       = false
loud (sucᵉ e)    = loud e
loud (pairᵉ a b) = loud a or loud b
loud (a ⁇ᵉ b)    = true
loud failᵉ       = false
loud (bindᵉ a b) = if-loud (snd (uses b)) (loud a) or loud b
loud (call c as) = loud* as (uses c) or loud c
loud (rec e z b) = loud e or loud z or loud b
loud* ε        fs       = false
loud* (as ▹ a) (fs , b) = loud* as fs or if-loud b (loud a)

------------------------------------------------------------------------
-- The keys of the values of the variables that are flagged

Used : (Γ : Ctx) → Flags Γ → Envᴸ Γ → ID → Set
Used ∅       fs       γ       i = ⊥
Used (Γ ▸ τ) (fs , b) (γ , t) i = Used Γ fs γ i ⊎ ((b ≡ true) × Inside τ i t)

or-left : (b c : Bool) → b ≡ true → (b or c) ≡ true
or-left true c e = refl

or-right : (b c : Bool) → c ≡ true → (b or c) ≡ true
or-right true  c e = refl
or-right false c e = e

private
  used-left : (Γ : Ctx) (fs gs : Flags Γ) (γ : Envᴸ Γ) {i : ID} → Used Γ fs γ i → Used Γ (both-flags Γ fs gs) γ i
  used-left (Γ ▸ τ) (fs , b) (gs , c) (γ , t) (inl u)       = inl (used-left Γ fs gs γ u)
  used-left (Γ ▸ τ) (fs , b) (gs , c) (γ , t) (inr (e , o)) = inr (or-left b c e , o)

  used-right : (Γ : Ctx) (fs gs : Flags Γ) (γ : Envᴸ Γ) {i : ID} → Used Γ gs γ i → Used Γ (both-flags Γ fs gs) γ i
  used-right (Γ ▸ τ) (fs , b) (gs , c) (γ , t) (inl u)       = inl (used-right Γ fs gs γ u)
  used-right (Γ ▸ τ) (fs , b) (gs , c) (γ , t) (inr (e , o)) = inr (or-right b c e , o)

  used-if : (Γ : Ctx) (b : Bool) (fs : Flags Γ) (γ : Envᴸ Γ) {i : ID} → b ≡ true → Used Γ fs γ i → Used Γ (if-used Γ b fs) γ i
  used-if Γ true fs γ e u = u

  used-this : ∀ {Γ τ} (x : Var Γ τ) (γ : Envᴸ Γ) {i : ID} → Inside τ i (valueᴸ x γ) → Used Γ (this-flag x) γ i
  used-this here      (γ , t) o = inr (refl , o)
  used-this (there x) (γ , t) o = inl (used-this x γ o)

  loud-if : (b l : Bool) → b ≡ true → l ≡ true → if-loud b l ≡ true
  loud-if true l e o = o

  no-key-fails : (τ : Ty) (t : Lifted τ) {i : ID} → Fails τ t → Inside τ i t → ⊥
  no-key-fails nat         t refl ()
  no-key-fails (nat ⊗ nat) t refl ()
  no-key-fails (nat ⊗ (_ ⊗ _)) ()
  no-key-fails ((_ ⊗ _) ⊗ _)   ()

  key-of-choice : (τ : Ty) (j : ID) (l r : Lifted τ) {i : ID} → Inside τ i (choiceOf τ j l r) → (i ≡ j) ⊎ (Inside τ i l ⊎ Inside τ i r)
  key-of-choice nat         j l r o = o
  key-of-choice (nat ⊗ nat) j l r o = o
  key-of-choice (nat ⊗ (_ ⊗ _)) j ()
  key-of-choice ((_ ⊗ _) ⊗ _)   j ()

------------------------------------------------------------------------
-- The theorem

-- A key of the region counts only if the term is loud.
Origin : Bool → Region → (Γ : Ctx) → Flags Γ → Envᴸ Γ → ID → Set
Origin l A Γ fs γ i = ((l ≡ true) × (A ∋ i)) ⊎ Used Γ fs γ i

private
  moved : {l m : Bool} {A B : Region} (Γ : Ctx) {fs gs : Flags Γ} (γ : Envᴸ Γ) {i : ID}
        → (l ≡ true → m ≡ true) → (A ∋ i → B ∋ i) → (Used Γ fs γ i → Used Γ gs γ i) → Origin l A Γ fs γ i → Origin m B Γ gs γ i
  moved Γ γ f g h (inl (e , a)) = inl (f e , g a)
  moved Γ γ f g h (inr u)       = inr (h u)

origin  : ∀ {Γ τ e f A} → Tr Γ τ e f A → (γ : Envᴸ Γ) (i : ID) → Inside τ i (f γ) → Origin (loud e) A Γ (uses e) γ i
origin* : ∀ {Γ Φ as gs A} → Tr* Γ Φ as gs A → (γ : Envᴸ Γ) (i : ID) (fs : Flags Φ) → Used Φ fs (gs γ) i → Origin (loud* as fs) A Γ (uses* as fs) γ i
origin {Γ} {τ} (varᵗ x eq) γ i o = inr (used-this x γ (subst (Inside τ i) (eq γ) o))
origin (zeroᵗ eq) γ i o = ⊥-elim (subst (insideᴺ i) (eq γ) o)
origin (sucᵗ eq t) γ i o = origin t γ i (subst (insideᴺ i) (eq γ) o)
origin {τ = τ} {f = f} (failᵗ eq) γ i o = ⊥-elim (no-key-fails τ (f γ) (eq γ) o)
origin {Γ} (pairᵗ {a = a} {b} eq t u _) γ i o = go (subst (insideᴾ i) (eq γ) o)
  where
  go : _ ⊎ _ → _
  go (inl p) = moved Γ γ (or-left (loud a) (loud b)) inl (used-left Γ (uses a) (uses b) γ) (origin t γ i p)
  go (inr q) = moved Γ γ (or-right (loud a) (loud b)) inr (used-right Γ (uses a) (uses b) γ) (origin u γ i q)
origin {Γ} {τ} (choiceᵗ {a = a} {b} {g = g} {h} j eq t u _ _) γ i o = go (key-of-choice τ j (g γ) (h γ) (subst (Inside τ i) (eq γ) o))
  where
  go : (i ≡ j) ⊎ _ → _
  go (inl e)       = inl (refl , inl e)
  go (inr (inl p)) = moved Γ γ (λ _ → refl) (λ a → inr (inl a)) (used-left Γ (uses a) (uses b) γ) (origin t γ i p)
  go (inr (inr q)) = moved Γ γ (λ _ → refl) (λ a → inr (inr a)) (used-right Γ (uses a) (uses b) γ) (origin u γ i q)
origin {Γ} {τ} (bindᵗ {σ = σ} {a = a} {b} {g = g} {A = A} {B} eq t u _) γ i o = go (origin u (γ , g γ) i (subst (Inside τ i) (eq γ) o))
  where
  v = snd (uses b)
  go : Origin (loud b) B (Γ ▸ σ) (uses b) (γ , g γ) i → _
  go (inl (e , q))       = inl (or-right (if-loud v (loud a)) (loud b) e , inr q)
  go (inr (inl w))       = inr (used-right Γ (if-used Γ v (uses a)) (fst (uses b)) γ w)
  go (inr (inr (e , p))) = moved Γ γ (λ l → or-left (if-loud v (loud a)) (loud b) (loud-if v (loud a) e l)) inl
    (λ w → used-left Γ (if-used Γ v (uses a)) (fst (uses b)) γ (used-if Γ v (uses a) γ e w)) (origin t γ i p)
origin {Γ} {τ} (callᵗ {Φ = Φ} {c = c} {as} {gs = gs} {A} {B} eq ts t _) γ i o = go (origin t (gs γ) i (subst (Inside τ i) (eq γ) o))
  where
  go : Origin (loud c) B Φ (uses c) (gs γ) i → _
  go (inl (e , q)) = inl (or-right (loud* as (uses c)) (loud c) e , inr q)
  go (inr w)       = moved Γ γ (or-left (loud* as (uses c)) (loud c)) inl (λ u → u) (origin* ts γ i (uses c) w)
origin {Γ} {τ} (recᵗ {e = e} {z} {b} {g = g} {A} {F} {fz} {fb} {zeros} {steps} {all} next s eq unfolds t tz tb rs _) γ i o = go (inner s (g γ) (subst (Inside τ i) (eq γ) o))
  where
  -- The recursion itself: one more source of keys, the argument
  Inner : Supply → Natᴸ → Set
  Inner s n = (((loud z or loud b) ≡ true) × (all s ∋ i)) ⊎ (insideᴺ i n ⊎ Used Γ (both-flags Γ (uses z) (fst (fst (uses b)))) γ i)
  inner : (s : Supply) (n : Natᴸ) → Inside τ i (F s n γ) → Inner s n
  inner s zeroᴸ o = from (origin (tz s) γ i (subst (Inside τ i) (Unfolds.at-zero unfolds s γ) o))
    where
    from : Origin (loud z) (zeros s) Γ (uses z) γ i → Inner s zeroᴸ
    from (inl (l , a)) = inl (or-left (loud z) (loud b) l , Steps.zero-in rs s i a)
    from (inr u)       = inr (inr (used-left Γ (uses z) (fst (fst (uses b))) γ u))
  inner s (sucᴸ n) o = from (origin (tb s) ((γ , n) , F (next s) n γ) i (subst (Inside τ i) (Unfolds.at-suc unfolds s n γ) o))
    where
    from : Origin (loud b) (steps s) (Γ ▸ nat ▸ τ) (uses b) ((γ , n) , F (next s) n γ) i → Inner s (sucᴸ n)
    from (inl (l , a))             = inl (or-right (loud z) (loud b) l , Steps.step-in rs s i a)
    from (inr (inl (inl u)))       = inr (inr (used-right Γ (uses z) (fst (fst (uses b))) γ u))
    from (inr (inl (inr (_ , p)))) = inr (inl p)
    from (inr (inr (_ , q)))       = below-it (inner (next s) n q)
      where
      below-it : Inner (next s) n → Inner s (sucᴸ n)
      below-it (inl (l , a)) = inl (l , Steps.next-in rs s i a)
      below-it (inr x)       = inr x
  inner s (choiceᴺ j l r) o = from (key-of-choice τ j (F s l γ) (F s r γ) (subst (Inside τ i) (Unfolds.at-choice unfolds s j l r γ) o))
    where
    wider : (n : Natᴸ) → (insideᴺ i n → insideᴺ i (choiceᴺ j l r)) → Inner s n → Inner s (choiceᴺ j l r)
    wider n f (inl x)       = inl x
    wider n f (inr (inl p)) = inr (inl (f p))
    wider n f (inr (inr u)) = inr (inr u)
    from : (i ≡ j) ⊎ (Inside τ i (F s l γ) ⊎ Inside τ i (F s r γ)) → Inner s (choiceᴺ j l r)
    from (inl e)       = inr (inl (inl e))
    from (inr (inl p)) = wider l (λ x → inr (inl x)) (inner s l p)
    from (inr (inr q)) = wider r (λ x → inr (inr x)) (inner s r q)
  inner s failᴺ o = ⊥-elim (no-key-fails τ (F s failᴺ γ) (Unfolds.at-fail unfolds s γ) o)
  zb = both-flags Γ (uses z) (fst (fst (uses b)))
  go : Inner s (g γ) → _
  go (inl (l , a)) = inl (or-right (loud e) (loud z or loud b) l , inr a)
  go (inr (inl p)) = moved Γ γ (or-left (loud e) (loud z or loud b)) inl (used-left Γ (uses e) zb γ) (origin t γ i p)
  go (inr (inr u)) = inr (used-right Γ (uses e) zb γ u)
origin {Γ} (inᵗ f t) γ i o = moved Γ γ (λ l → l) (f i) (λ u → u) (origin t γ i o)
origin* εᵗ γ i fs ()
origin* {Γ} (_▹ᵗ_ {as = as} {a} ts t) γ i (fs , b) (inl u) =
  moved Γ γ (or-left (loud* as fs) (if-loud b (loud a))) inl (used-left Γ (uses* as fs) (if-used Γ b (uses a)) γ) (origin* ts γ i fs u)
origin* {Γ} (_▹ᵗ_ {as = as} {a} ts t) γ i (fs , b) (inr (e , o)) =
  moved Γ γ (λ l → or-right (loud* as fs) (if-loud b (loud a)) (loud-if b (loud a) e l)) inr
    (λ u → used-right Γ (uses* as fs) (if-used Γ b (uses a)) γ (used-if Γ b (uses a) γ e u)) (origin t γ i o)
origin* {Γ} (in* f ts) γ i fs u = moved Γ γ (λ l → l) (f i) (λ u → u) (origin* ts γ i fs u)
