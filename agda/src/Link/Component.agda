{-# OPTIONS --safe --cubical-compatible #-}

-- What a generated function has to satisfy so that every caller can use it, and
-- three ways of calling it that are correct for whatever satisfies this. The
-- function is a parameter: nothing here looks into its body.
module Link.Component where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below; own; own-left; own-right; below-left; below-right)
open import Kics.Examples using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; observeNat)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (_≟ᴺ_)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow
open import Link.Runs
open import Link.Statement using (Agrees; flip≅)

------------------------------------------------------------------------
-- The two premises on the caller's side: no decision has been made at an identity
-- of the supply `s`, and none of them is in the argument.

Clear : Supply → Decisions → Set
Clear s δ = (i : ID) → Below s i → decided i δ ≡ nothing

Foreign : Supply → Natᴸ → Set
Foreign s t = (i : ID) → i inside t → Below s i → ⊥

Separate : Supply → Supply → Set
Separate s s′ = (i : ID) → Below s i → Below s′ i → ⊥

-- The source derivations that demand exactly `q` of the variable.
Uses : Exp (∅ ▸ nat) nat → Natᵖ → Natᵖ → Set
Uses e q p = (tt , q) ⊢ e ⇓ ((tt , q) , p)

-- The lifted function `f` does what `e` says, for every argument, also one that
-- is evaluated in part, that fails, or whose choices the caller has decided. To
-- demand `p` of the result is to demand some `q` of the argument, once, and to
-- take a derivation of the source from `q` to `p`. `observes` and `holds` say that
-- it leaves the caller's identities alone: it decides those of the argument as
-- that demand does, and any other one belongs to its supply.
record Component (e : Exp (∅ ▸ nat) nat) (f : Supply → Natᴸ → Natᴸ) : Set where
  field
    runs  : (s : Supply) (t : Natᴸ) (δ : Decisions) (p : Natᵖ) → Clear s δ → Foreign s t
          → Starts δ (f s t) p ≅ Σ Natᵖ λ q → Starts? δ t q × Uses e q p
    seen  : (s : Supply) (t : Natᴸ) (δ : Decisions) (p : Natᵖ) (c : Clear s δ) (o : Foreign s t)
            (x : Σ Natᵖ λ q → Starts? δ t q × Uses e q p) (i : ID) → i inside t
          → decided i (fst (from (runs s t δ p c o) x)) ≡ decided i (fst (fst (snd x)))
    holds : (s : Supply) (t : Natᴸ) (i : ID) → i inside f s t → (i inside t) ⊎ Below s i

-- The same for a program without arguments.
record Closed (e : Exp ∅ nat) (g : Supply → Natᴸ) : Set where
  field
    runs  : (s : Supply) (δ : Decisions) (p : Natᵖ) → Clear s δ → Starts δ (g s) p ≅ (tt ⊢ e ⇓ (tt , p))
    holds : (s : Supply) (i : ID) → i inside g s → Below s i

------------------------------------------------------------------------
-- Correspondences

swap≅ : {A : Set} {B : Set} {C : A → B → Set} → Σ A (λ a → Σ B (C a)) ≅ Σ B (λ b → Σ A λ a → C a b)
swap≅ = iso (λ { (a , b , c) → b , a , c }) (λ { (b , a , c) → a , b , c }) (λ _ → refl) (λ _ → refl)

-- A correspondence may replace the first component of a pair.
module _ {A B : Set} (c : A ≅ B) (P : A → Set) where
  private
    -- `from-to c`, changed so that it is coherent with `to-from c`.
    η : (a : A) → from c (to c a) ≡ a
    η a = trans (sym (from-to c (from c (to c a)))) (trans (cong (from c) (to-from c (to c a))) (from-to c a))

    natural : {f : A → A} (h : (a : A) → f a ≡ a) {x y : A} (e : x ≡ y) → trans (cong f e) (h y) ≡ trans (h x) e
    natural h {x} refl = sym (right-unit (h x))
      where
      right-unit : {x y : A} (e : x ≡ y) → trans e refl ≡ e
      right-unit refl = refl

    cancel : {x y z : A} (p : x ≡ y) (q : y ≡ z) → trans (sym p) (trans p q) ≡ q
    cancel refl q = refl

    unnatural : {f : B → B} (h : (b : B) → f b ≡ b) (b : B) → h (f b) ≡ cong f (h b)
    unnatural {f} h b = trans (sym (step (h b) (h (f b)))) (trans (cong (λ e → trans e (sym (h b))) (sym (nat′ (h b)))) (step (h b) (cong f (h b))))
      where
      nat′ : {x y : B} (e : x ≡ y) → trans (cong f e) (h y) ≡ trans (h x) e
      nat′ {x} refl = sym (runit (h x))
        where
        runit : {x y : B} (e : x ≡ y) → trans e refl ≡ e
        runit refl = refl
      step : {x y z : B} (q : y ≡ z) (p : x ≡ y) → trans (trans p q) (sym q) ≡ p
      step refl refl = refl

    cong-∘ : {x y : B} (e : x ≡ y) → cong (from c) (cong (λ b → to c (from c b)) e) ≡ cong (λ a → from c (to c a)) (cong (from c) e)
    cong-∘ refl = refl

    coherent : (b : B) → η (from c b) ≡ cong (from c) (to-from c b)
    coherent b = trans
      (cong (λ e → trans (sym (from-to c (from c (to c (from c b))))) (trans e (from-to c (from c b))))
        (trans (cong (cong (from c)) (unnatural (to-from c) b)) (cong-∘ (to-from c b))))
      (trans (cong (trans (sym (from-to c (from c (to c (from c b)))))) (natural (from-to c) (cong (from c) (to-from c b))))
        (cancel (from-to c (from c (to c (from c b)))) (cong (from c) (to-from c b))))

    over : {a a′ : A} (e : a ≡ a′) (p : P a′) → _≡_ {A = Σ A P} (a , subst P (sym e) p) (a′ , p)
    over refl p = refl

    under : {b b′ : B} (e : b ≡ b′) (p : P (from c b′)) → _≡_ {A = Σ B λ b → P (from c b)} (b , subst P (sym (cong (from c) e)) p) (b′ , p)
    under refl p = refl

  along : Σ B (λ b → P (from c b)) ≅ Σ A P
  along = iso (λ { (b , p) → from c b , p }) (λ { (a , p) → to c a , subst P (sym (η a)) p })
    (λ { (b , p) → trans (cong (λ e → to c (from c b) , subst P (sym e) p) (coherent b)) (under (to-from c b) p) })
    (λ { (a , p) → over (η a) p })

-- To be able to skip is the same on both sides.
starts? : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) → Starts? δ t p ≅ (⊥ᵖ ≡ p) ⊎ Starts δ t p
starts? δ t p = iso
  (λ { (_ , inl _ , e , _) → inl e ; (ω , inr a , e) → inr (ω , a , e) })
  (λ { (inl e) → δ , inl tt , e , refl ; (inr (ω , a , e)) → ω , inr a , e })
  (λ { (_ , inl _ , e , refl) → refl ; (ω , inr a , e) → refl })
  (λ { (inl e) → refl ; (inr _) → refl })

skipped≅ : {p : Natᵖ} → (⊥ᵖ ≡ p) ≅ _≡_ {A = Yield ∅ nat} (tt , ⊥ᵖ) (tt , p)
skipped≅ = iso (cong (tt ,_)) (cong snd) (λ e → part-unique nat _ e) (λ e → eta e)
  where
  eta : {x y : Yield ∅ nat} (e : x ≡ y) → cong (tt ,_) (cong snd e) ≡ e
  eta refl = refl

closed? : {e : Exp ∅ nat} {g : Supply → Natᴸ} (A : Closed e g) (s : Supply) (δ : Decisions) (p : Natᵖ) → Clear s δ
        → Starts? δ (g s) p ≅ (tt ⊢ e ⇓? (tt , p))
closed? A s δ p c = starts? δ _ p ∘≅ (skipped≅ ⊎≅ Closed.runs A s δ p c)

------------------------------------------------------------------------
-- The rules of the source, at one exact demand

call≅ : (e : Exp (∅ ▸ nat) nat) (a : Exp ∅ nat) (y : Yield ∅ nat)
      → Σ Natᵖ (λ q → (tt ⊢ a ⇓? (tt , q)) × Uses e q (snd y)) ≅ (tt ⊢ call e (ε ▹ a) ⇓ y)
call≅ e a y = iso
  (λ { (q , d , k) → (tt , (tt , q)) , ((tt , tt) , refl , (tt , q) , d , refl) , ((tt , q) , snd y) , k , refl , refl })
  (λ { (_ , (_ , refl , (_ , q) , d , refl) , _ , k , refl , refl) → q , d , k })
  (λ _ → refl)
  (λ { (_ , (_ , refl , (_ , q) , d , refl) , _ , k , refl , refl) → refl })

bind≅ : (e : Exp (∅ ▸ nat) nat) (a : Exp ∅ nat) (y : Yield ∅ nat)
      → Σ Natᵖ (λ q → (tt ⊢ a ⇓? (tt , q)) × Uses e q (snd y)) ≅ (tt ⊢ bindᵉ a e ⇓ y)
bind≅ e a y = iso
  (λ { (q , d , k) → (tt , q) , d , ((tt , q) , snd y) , k , refl , refl })
  (λ { ((_ , q) , d , _ , k , refl , refl) → q , d , k })
  (λ _ → refl)
  (λ { ((_ , q) , d , _ , k , refl , refl) → refl })

------------------------------------------------------------------------
-- Calls of a component. The two supplies may be any that share no identity.

module _ {e : Exp (∅ ▸ nat) nat} {f : Supply → Natᴸ → Natᴸ} {a : Exp ∅ nat} {g : Supply → Natᴸ}
  (C : Component e f) (A : Closed a g) (callee argument : Supply → Supply)
  (in-callee : (s : Supply) (i : ID) → Below (callee s) i → Below s i)
  (in-argument : (s : Supply) (i : ID) → Below (argument s) i → Below s i)
  (separate : (s : Supply) → Separate (argument s) (callee s)) where

  private
    program : Supply → Natᴸ
    program s = f (callee s) (g (argument s))

    applied : (s : Supply) (δ : Decisions) (p : Natᵖ) → Clear s δ
            → Starts δ (program s) p ≅ Σ Natᵖ λ q → (tt ⊢ a ⇓? (tt , q)) × Uses e q p
    applied s δ p c =
      Component.runs C (callee s) (g (argument s)) δ p (λ i b → c i (in-callee s i b)) (λ i o → separate s i (Closed.holds A _ i o))
      ∘≅ Σ≅ λ q → ×≅ (closed? A (argument s) δ q (λ i b → c i (in-argument s i b))) id≅

    held : (s : Supply) (i : ID) → i inside program s → Below s i
    held s i o with Component.holds C (callee s) (g (argument s)) i o
    ... | inl o′ = in-argument s i (Closed.holds A (argument s) i o′)
    ... | inr b  = in-callee s i b

  called : Closed (call e (ε ▹ a)) program
  called = record { runs = λ s δ p c → applied s δ p c ∘≅ call≅ e a (tt , p) ; holds = held }

  bound : Closed (bindᵉ a e) program
  bound = record { runs = λ s δ p c → applied s δ p c ∘≅ bind≅ e a (tt , p) ; holds = held }

-- What a client observes of a closed program.
clear : (s : Supply) → Clear s []
clear s i b = refl

agrees : {e : Exp ∅ nat} {g : Supply → Natᴸ} → Closed e g → Agrees e g observeNat
agrees {e} {g} A v = flip≅ (Derivation-≅ ∘≅ Closed.runs A [] [] (wholeᴺ v) (clear []))
  where
  bind-ret : (δ : Decisions) (t : Tree Nat) → Derivation δ (t >>=ᵀ ret) v ≅ Derivation δ t v
  bind-ret δ (ret _) = id≅
  bind-ret δ fail    = id≅
  bind-ret δ (choice i l r) = go (decided i δ)
    where
    go : (m : Maybe Bool) → DerivationC m δ i (l >>=ᵀ ret) (r >>=ᵀ ret) v ≅ DerivationC m δ i l r v
    go (just false) = bind-ret δ l
    go (just true)  = bind-ret δ r
    go nothing      = bind-ret _ l ⊎≅ bind-ret _ r
  at-v : Observed [] (g []) ret v ≅ Starts [] (g []) (wholeᴺ v)
  at-v = iso (λ { (_ , ω , a , refl) → ω , a }) (λ { (ω , a) → v , ω , a , refl }) (λ { (_ , ω , a , refl) → refl }) (λ _ → refl)
  Derivation-≅ : Derivation [] (observeNat (g [])) v ≅ Starts [] (g []) (wholeᴺ v)
  Derivation-≅ = flip≅ (bind-ret [] (observeNat (g []))) ∘≅ (observed [] (g []) ret v ∘≅ at-v)

------------------------------------------------------------------------
-- Small components, and closed programs that make a choice of their own

-- A use of the variable itself. It takes a supply and allocates nothing.
variable-itself : Component (var here) (λ s t → t)
variable-itself = record
  { runs  = λ s t δ p _ _ → iso (forth δ t p) (back δ t p) (forth-back δ t p) (back-forth δ t p)
  ; seen  = λ { s t δ p _ _ (q , (ω , a) , d) i _ → refl′ δ t p q ω a d i }
  ; holds = λ s t i o → inl o
  }
  where
  use : (p : Natᵖ) → Some nat p → Uses (var here) p p
  use p s = p , parts-from nat p p s (reflᴺ p) , refl
  forth : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) → Starts δ t p → Σ Natᵖ λ q → Starts? δ t q × Uses (var here) q p
  forth δ t p (ω , a , e , f) = p , (ω , inr a , e , f) , use p (subst (Some nat) e (part-some δ t a))
  only-demand : (q p : Natᵖ) → Uses (var here) q p → (q ≡ p) × Some nat p
  only-demand q p (r , m , e) = trans (sym (cong (λ y → snd (fst y)) e)) (cong snd e) , subst (Some nat) (cong snd e) (fst (parts-to nat r q m))
  strip : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) → Some nat p → Starts? δ t p → Starts δ t p
  strip δ t p s (ω , inl _ , e , _) = ⊥-elim (subst (Some nat) (sym e) s)
  strip δ t p s (ω , inr a , e)     = ω , a , e
  back : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) → (Σ Natᵖ λ q → Starts? δ t q × Uses (var here) q p) → Starts δ t p
  back δ t p (q , a , d) = strip δ t p (snd (only-demand q p d)) (subst (Starts? δ t) (fst (only-demand q p d)) a)
  subst-loop : {A : Set} (P : A → Set) → Discrete A → {a : A} (e : a ≡ a) (x : P a) → subst P e x ≡ x
  subst-loop P d e x = cong (λ e → subst P e x) (unique d e refl)
  forth-back : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) (x : Starts δ t p) → back δ t p (forth δ t p x) ≡ x
  forth-back δ t p (ω , a , e , f) = cong (strip δ t p (snd (only-demand p p (use p (subst (Some nat) e (part-some δ t a)))))) (subst-loop (Starts? δ t) _≟ᴺ_ (fst (only-demand p p (use p (subst (Some nat) e (part-some δ t a))))) (ω , inr a , e , f))
  back-forth : (δ : Decisions) (t : Natᴸ) (p : Natᵖ) (x : _) → forth δ t p (back δ t p x) ≡ x
  back-forth δ t p (q , a , d) = go (fst (only-demand q p d)) a d (snd (only-demand q p d))
    where
    go : {q p : Natᵖ} (e : q ≡ p) (a : Starts? δ t q) (d : Uses (var here) q p) (s : Some nat p)
       → forth δ t p (strip δ t p s (subst (Starts? δ t) e a)) ≡ (q , a , d)
    go refl (ω , inl _ , e , _) d s = ⊥-elim (subst (Some nat) (sym e) s)
    go refl (ω , inr a , e , f) d s = cong (λ d → _ , (ω , inr a , e , f) , d) (quiet-once (var here) tt _ d)
  refl′ : (δ : Decisions) (t : Natᴸ) (p q : Natᵖ) (ω : Decisions) (a : Reach? δ t q ω) (d : Uses (var here) q p) (i : ID)
        → decided i (fst (back δ t p (q , (ω , a) , d))) ≡ decided i ω
  refl′ δ t p q ω a d i = go (fst (only-demand q p d)) (snd (only-demand q p d)) a
    where
    go : {q p : Natᵖ} (e : q ≡ p) (s : Some nat p) (a : Reach? δ t q ω) → decided i (fst (strip δ t p s (subst (Starts? δ t) e (ω , a)))) ≡ decided i ω
    go refl s (inl _ , e , _) = ⊥-elim (subst (Some nat) (sym e) s)
    go refl s (inr a , e)     = refl

-- A call on the variable is the component again.
on-variable : {e : Exp (∅ ▸ nat) nat} {f : Supply → Natᴸ → Natᴸ} → Component e f → Component (call e (ε ▹ var here)) f
on-variable {e} {f} C = record
  { runs  = λ s t δ p c o → Component.runs C s t δ p c o ∘≅ Σ≅ λ q → ×≅ id≅ (uses q p)
  ; seen  = λ { s t δ p c o (q , a , d) i j → Component.seen C s t δ p c o (q , a , from (uses q p) d) i j }
  ; holds = Component.holds C
  }
  where
  uses : (q p : Natᵖ) → Uses e q p ≅ Uses (call e (ε ▹ var here)) q p
  uses q p = iso up down down-up up-down
    where
    moved : {r q p′ p : Natᵖ} → r ≡ q → p′ ≡ p → Uses e r p′ → Uses e q p
    moved refl refl k = k
    moved-same : {r q p′ p r₀ p₀ : Natᵖ} (u : r ≡ q) (v : p′ ≡ p) (k : Uses e r p′) (c : Uses e r₀ p₀) → Same e k c → Same e (moved u v k) c
    moved-same refl refl k c s = s
    pass : (q : Natᵖ) → (tt , q) ⊢ var here ⇓? ((tt , q) , q)
    pass q with some? nat q
    ... | inl e = inl (cong (λ q → (tt , q) , q) e)
    ... | inr s = inr (q , parts-from nat q q s (reflᴺ q) , refl)
    passed : {q : Natᵖ} {Δ : Env (∅ ▸ nat)} {r : Natᵖ} → (tt , q) ⊢ var here ⇓? (Δ , r) → snd Δ ≡ r
    passed (inl e) = trans (sym (cong (λ y → snd (fst y)) e)) (cong snd e)
    passed (inr (_ , _ , e)) = trans (sym (cong (λ y → snd (fst y)) e)) (cong snd e)
    up : Uses e q p → Uses (call e (ε ▹ var here)) q p
    up d = ((tt , q) , (tt , q)) , (((tt , ⊥ᵖ) , tt) , refl , ((tt , q) , q) , pass q , refl) , ((tt , q) , p) , d , refl , refl
    down : Uses (call e (ε ▹ var here)) q p → Uses e q p
    down (_ , (_ , refl , (Δ , r) , d , refl) , (_ , p′) , k , refl , g) =
      moved (trans (sym (passed d)) (cong (λ y → snd (fst y)) g)) (cong snd g) k
    down-up : (d : Uses e q p) → down (up d) ≡ d
    down-up d = unique-derivation e _ d (moved-same _ _ d d (same-refl e d))
    up-down : (d : Uses (call e (ε ▹ var here)) q p) → up (down d) ≡ d
    up-down d@(_ , (_ , refl , (Δ , r) , a , refl) , (_ , p′) , k , refl , g) =
      unique-derivation (call e (ε ▹ var here)) _ d
        (quiet-same* (ε ▹ var here) _ (((tt , ⊥ᵖ) , tt) , refl , ((tt , q) , q) , pass q , refl) (((tt , ⊥ᵖ) , tt) , refl , (Δ , r) , a , refl)
        , moved-same _ _ k k (same-refl e k))

-- A call of a program without arguments, in any context.
module _ {e : Exp ∅ nat} {g : Supply → Natᴸ} (A : Closed e g) where

  called₀ : Closed (call e ε) g
  called₀ = record { runs = λ s δ p c → Closed.runs A s δ p c ∘≅ calls (tt , p) ; holds = Closed.holds A }
    where
    calls : (y : Yield ∅ nat) → (tt ⊢ e ⇓ y) ≅ (tt ⊢ call e ε ⇓ y)
    calls y = iso (λ d → (tt , tt) , refl , y , d , refl , refl) (λ { (_ , refl , _ , d , refl , refl) → d })
      (λ _ → refl) (λ { (_ , refl , _ , d , refl , refl) → refl })

  -- With an argument it is a component that doesn't look at it. The choices are its
  -- own: whatever the caller has decided, each call of it decides again.
  constant : (inner : Supply → Supply) → ((s : Supply) (i : ID) → Below (inner s) i → Below s i)
           → Component (call e ε) (λ s t → g (inner s))
  constant inner inside-of = record
    { runs  = λ s t δ p c o → Closed.runs A (inner s) δ p (own-clear s δ c) ∘≅ ignored t δ p
    ; seen  = λ { s t δ p c o (q , (ω , a) , d) i j → trans
        (outside δ _ (g (inner s)) p (go-on δ _ (snd (from (Closed.runs A (inner s) δ p (own-clear s δ c)) (from (ignored t δ p) (q , (ω , a) , d)))))
          i (λ h → o i j (inside-of s i (Closed.holds A (inner s) i h))))
        (cong (decided i) (untouched t δ ω (subst (λ q → Reach? δ t q ω) (sym (no-use q p d)) a))) }
    ; holds = λ s t i h → inr (inside-of s i (Closed.holds A (inner s) i h))
    }
    where
    own-clear : (s : Supply) (δ : Decisions) → Clear s δ → Clear (inner s) δ
    own-clear s δ c i b = c i (inside-of s i b)
    no-use : (q p : Natᵖ) → Uses (call e ε) q p → ⊥ᵖ ≡ q
    no-use q p (_ , refl , _ , _ , _ , e) = cong (λ y → snd (fst y)) e
    untouched : (t : Natᴸ) (δ ω : Decisions) → Reach? δ t ⊥ᵖ ω → δ ≡ ω
    untouched t δ ω (inl _ , _ , f) = f
    untouched t δ ω (inr a , e , _) = ⊥-elim (subst (Some nat) e (part-some δ t a))
    ignored : (t : Natᴸ) (δ : Decisions) (p : Natᵖ) → (tt ⊢ e ⇓ (tt , p)) ≅ Σ Natᵖ λ q → Starts? δ t q × Uses (call e ε) q p
    ignored t δ p = iso up (λ { (_ , _ , d) → down d }) (λ _ → refl) (λ { (q , a , d) → up-down q a d (no-use q p d) })
      where
      up : tt ⊢ e ⇓ (tt , p) → Σ Natᵖ λ q → Starts? δ t q × Uses (call e ε) q p
      up d = ⊥ᵖ , (δ , skip δ t) , (((tt , ⊥ᵖ) , tt) , refl , (tt , p) , d , refl , refl)
      down : {q : Natᵖ} → Uses (call e ε) q p → tt ⊢ e ⇓ (tt , p)
      down (_ , refl , (_ , p′) , d , _ , f) = subst (λ p → tt ⊢ e ⇓ (tt , p)) (cong snd f) d
      back : (d : Uses (call e ε) ⊥ᵖ p) → snd (snd (up (down d))) ≡ d
      back d@(_ , refl , (_ , p′) , k , refl , f) = unique-derivation (call e ε) {ρ = tt , ⊥ᵖ} {y = (tt , ⊥ᵖ) , p} (snd (snd (up (down {⊥ᵖ} d)))) d (tt , kept (cong snd f) k)
        where
        kept : {p′ p : Natᵖ} (f : p′ ≡ p) (k : tt ⊢ e ⇓ (tt , p′)) → Same e (subst (λ p → tt ⊢ e ⇓ (tt , p)) f k) k
        kept refl k = same-refl e k
      up-down : (q : Natᵖ) (a : Starts? δ t q) (d : Uses (call e ε) q p) → ⊥ᵖ ≡ q → up (down d) ≡ (q , a , d)
      up-down .⊥ᵖ a d refl = cong (⊥ᵖ ,_) (pair≡ (skips a) (back d))
        where
        skips : (a : Starts? δ t ⊥ᵖ) → (δ , skip δ t) ≡ a
        skips a = reach-once δ t (δ , skip δ t) a (fst a) (on t δ (fst a) (reach-keeps δ t {⊥ᵖ} (snd a))) (λ _ _ _ e → e)

zero-closed : Closed zeroᵉ (λ _ → zeroᴸ)
zero-closed = record
  { runs  = λ s δ p c → iso (λ { (_ , _ , e , _) → cong (tt ,_) e }) (λ e → δ , tt , cong snd e , refl)
      (λ { (_ , _ , e , refl) → cong (λ e → δ , tt , e , refl) (part-unique nat _ e) }) (λ e → unique yield-eq _ e)
  ; holds = λ _ _ () }

suc-closed : {e : Exp ∅ nat} {g : Supply → Natᴸ} → Closed e g → Closed (sucᵉ e) (λ s → sucᴸ (g s))
suc-closed {e} {g} A = record { runs = runs ; holds = Closed.holds A }
  where
  runs : (s : Supply) (δ : Decisions) (p : Natᵖ) → Clear s δ → Starts δ (sucᴸ (g s)) p ≅ (tt ⊢ sucᵉ e ⇓ (tt , p))
  runs s δ p c = field-first ∘≅ Σ≅ λ { (_ , q) → ×≅ (closed? A s δ q c) id≅ }
    where
    field-first : Starts δ (sucᴸ (g s)) p ≅ Σ (Yield ∅ nat) λ y → Starts? δ (g s) (snd y) × _≡_ {A = Yield ∅ nat} (tt , sucᵖ (snd y)) (tt , p)
    field-first = iso (λ { (ω , a , e , f) → (tt , part? δ (g s) a) , (ω , a , refl , f) , cong (tt ,_) e })
        (λ { (_ , (ω , a , e , f) , h) → ω , a , trans (cong sucᵖ e) (cong snd h) , f })
        (λ { (ω , a , e , f) → cong (λ e → ω , a , e , f) (part-unique nat _ e) })
        (λ { (_ , (ω , a , refl , f) , h) → cong (λ h → _ , (ω , a , refl , f) , h) (unique yield-eq _ h) })

-- Two alternatives, under the identity of the choice's own place.
choice-closed : {a b : Exp ∅ nat} {g h : Supply → Natᴸ} → Closed a g → Closed b h
              → Closed (a ⁇ᵉ b) (λ s → choiceᴺ (ident s) (g (left s)) (h (right s)))
choice-closed {a} {b} {g} {h} A B = record
  { runs  = λ s δ p c → open-choice s δ p (c s (own s)) ∘≅
      (Closed.runs A (left s) ((s , false) ∷ δ) p (λ i j → trans (decided-other i s false δ λ { refl → own-left s j }) (c i (below-left s j)))
       ⊎≅ Closed.runs B (right s) ((s , true) ∷ δ) p (λ i j → trans (decided-other i s true δ λ { refl → own-right s j }) (c i (below-right s j))))
  ; holds = λ { s i (inl refl) → own s ; s i (inr (inl o)) → below-left s (Closed.holds A (left s) i o)
              ; s i (inr (inr o)) → below-right s (Closed.holds B (right s) i o) }
  }
  where
  open-choice : (s : Supply) (δ : Decisions) (p : Natᵖ) → decided s δ ≡ nothing
              → Starts δ (choiceᴺ (ident s) (g (left s)) (h (right s))) p
              ≅ Starts ((s , false) ∷ δ) (g (left s)) p ⊎ Starts ((s , true) ∷ δ) (h (right s)) p
  open-choice s δ p = go (decided s δ)
    where
    l = g (left s)
    r = h (right s)
    go : (m : Maybe Bool) → m ≡ nothing → Σ Decisions (λ ω → Σ (RunC m δ s l r) λ a → (partC m δ s l r a ≡ p) × (afterC m δ s l r a ≡ ω))
       ≅ Starts ((s , false) ∷ δ) l p ⊎ Starts ((s , true) ∷ δ) r p
    go nothing e = iso (λ { (ω , inl a , f) → inl (ω , a , f) ; (ω , inr a , f) → inr (ω , a , f) })
      (λ { (inl (ω , a , f)) → ω , inl a , f ; (inr (ω , a , f)) → ω , inr a , f })
      (λ { (ω , inl a , f) → refl ; (ω , inr a , f) → refl }) (λ { (inl _) → refl ; (inr _) → refl })
    go (just _) e = ⊥-elim (nothing≢just (sym e))
