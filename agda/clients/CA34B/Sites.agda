{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: the draw sites of a program, read off its TRANSLATION EVIDENCE (Link.Translate).
-- Nobody writes a path. The evidence has a rule for each construct, and the rule for a recursion
-- names the supply where it starts and how the supply goes on.
module CA34B.Sites where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types using (Natᴸ)
open import Meaning.Demand using (Ctx; Ty; Exp; Var; Args; here; there; nat; var; sucᵉ; _⁇ᵉ_)
open import Link.Read using (Envᴸ)
open import Link.Translate

------------------------------------------------------------------------
-- 1. A draw counts down: each step offers its number, or goes on. The source term of the step
-- says so: `suc n ⁇ (the result of the next step)`.

counts-down : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Bool
counts-down (a ⁇ᵉ b) = this a && later b
  where
  here? : {Γ : Ctx} {τ : Ty} → Var Γ τ → Bool
  here? here      = true
  here? (there _) = false
  next? : {Γ : Ctx} {τ : Ty} → Var Γ τ → Bool
  next? here      = false
  next? (there x) = here? x
  number later : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Bool
  number (var x) = next? x
  number _       = false
  later (var x) = here? x
  later _       = false
  this : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Bool
  this (sucᵉ a) = number a
  this _        = false
counts-down _ = false

record Site : Set where
  constructor draw
  field
    place  : Supply               -- of the first question
    next   : Supply → Supply      -- from one question to the one after it
    key    : Supply → Maybe ID    -- the name that a step uses at its supply
    bound  : Natᴸ                 -- the number that the draw starts from
    region : Region               -- where all its names are
open Site public

-- The name of the first choice in some evidence
first-choice : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → _} {A : Region} → Tr Γ τ e f A → Maybe ID
first-choice (choiceᵗ i _ _ _ _ _) = just i
first-choice (inᵗ _ t)             = first-choice t
first-choice _                     = nothing

only-if-draw : Bool → Site → List Site
only-if-draw true  σ = σ ∷ []
only-if-draw false σ = []

-- The draws of a program, for given arguments, in the order of its source term
sites  : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → _} {A : Region} → Tr Γ τ e f A → Envᴸ Γ → List Site
sites* : {Γ Φ : Ctx} {as : Args Γ Φ} {gs : Envᴸ Γ → Envᴸ Φ} {A : Region} → Tr* Γ Φ as gs A → Envᴸ Γ → List Site
sites (varᵗ _ _)            γ = []
sites (zeroᵗ _)             γ = []
sites (sucᵗ _ t)            γ = sites t γ
sites (failᵗ _)             γ = []
sites (pairᵗ _ t u _)       γ = sites t γ ++ sites u γ
sites (choiceᵗ _ _ _ _ _ _) γ = []                          -- not covered, see below
sites (bindᵗ {g = g} _ t u _)   γ = sites t γ ++ sites u (γ , g γ)
sites (callᵗ {gs = gs} _ ts t _) γ = sites* ts γ ++ sites t (gs γ)
sites (recᵗ {b = b} {g = g} {all = all} next s _ _ t _ step _ _) γ =
  sites t γ ++ only-if-draw (counts-down b) (draw s next (λ s → first-choice (step s)) (g γ) (all s))
sites (inᵗ _ t)             γ = sites t γ
sites* εᵗ         γ = []
sites* (ts ▹ᵗ t)  γ = sites* ts γ ++ sites t γ
sites* (in* _ ts) γ = sites* ts γ

------------------------------------------------------------------------
-- 2. What is covered: every choice belongs to a draw that is listed. A choice outside a draw
-- isn't covered, and neither is one in another recursion.

Quiet  : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → _} {A : Region} → Tr Γ τ e f A → Set
Quiet* : {Γ Φ : Ctx} {as : Args Γ Φ} {gs : Envᴸ Γ → Envᴸ Φ} {A : Region} → Tr* Γ Φ as gs A → Set
Quiet (varᵗ _ _)            = ⊤
Quiet (zeroᵗ _)             = ⊤
Quiet (sucᵗ _ t)            = Quiet t
Quiet (failᵗ _)             = ⊤
Quiet (pairᵗ _ t u _)       = Quiet t × Quiet u
Quiet (choiceᵗ _ _ _ _ _ _) = ⊥
Quiet (bindᵗ _ t u _)       = Quiet t × Quiet u
Quiet (callᵗ _ ts t _)      = Quiet* ts × Quiet t
Quiet (recᵗ _ _ _ _ t zeros step _ _) = Quiet t × ((s : Supply) → Quiet (zeros s)) × ((s : Supply) → Quiet (step s))
Quiet (inᵗ _ t)             = Quiet t
Quiet* εᵗ         = ⊤
Quiet* (ts ▹ᵗ t)  = Quiet* ts × Quiet t
Quiet* (in* _ ts) = Quiet* ts

Covered  : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → _} {A : Region} → Tr Γ τ e f A → Set
Covered* : {Γ Φ : Ctx} {as : Args Γ Φ} {gs : Envᴸ Γ → Envᴸ Φ} {A : Region} → Tr* Γ Φ as gs A → Set
Covered (varᵗ _ _)            = ⊤
Covered (zeroᵗ _)             = ⊤
Covered (sucᵗ _ t)            = Covered t
Covered (failᵗ _)             = ⊤
Covered (pairᵗ _ t u _)       = Covered t × Covered u
Covered (choiceᵗ _ _ _ _ _ _) = ⊥
Covered (bindᵗ _ t u _)       = Covered t × Covered u
Covered (callᵗ _ ts t _)      = Covered* ts × Covered t
Covered (recᵗ {b = b} _ _ _ _ t zeros step _ _) = Covered t × ((s : Supply) → Quiet (zeros s)) × steps-of (counts-down b)
  where
  steps-of : Bool → Set
  steps-of true  = ⊤
  steps-of false = (s : Supply) → Quiet (step s)
Covered (inᵗ _ t)             = Covered t
Covered* εᵗ         = ⊤
Covered* (ts ▹ᵗ t)  = Covered* ts × Covered t
Covered* (in* _ ts) = Covered* ts

------------------------------------------------------------------------
-- 3. The evidence also separates the draws: the regions of any two that are listed share no name.
-- Without the rules' own separations this would have to be proved from the paths.

Inside : Region → List Site → Set
Inside A []      = ⊤
Inside A (σ ∷ l) = (region σ ⊆ A) × Inside A l

Clear : Site → List Site → Set
Clear σ []      = ⊤
Clear σ (τ ∷ l) = Apart (region σ) (region τ) × Clear σ l

Separate : List Site → Set
Separate []      = ⊤
Separate (σ ∷ l) = Clear σ l × Separate l

private
  larger : {A B : Region} → A ⊆ B → (l : List Site) → Inside A l → Inside B l
  larger h []      p       = tt
  larger h (σ ∷ l) (p , q) = (λ i r → h i (p i r)) , larger h l q

  inside-++ : {A : Region} (l m : List Site) → Inside A l → Inside A m → Inside A (l ++ m)
  inside-++ []      m p       q = q
  inside-++ (σ ∷ l) m (p , r) q = p , inside-++ l m r q

  both-inside : {A B : Region} (l m : List Site) → Inside A l → Inside B m → Inside (A ∪ B) (l ++ m)
  both-inside l m p q = inside-++ l m (larger (λ i → inl) l p) (larger (λ i → inr) m q)

  clear-++ : (σ : Site) (l m : List Site) → Clear σ l → Clear σ m → Clear σ (l ++ m)
  clear-++ σ []      m p       q = q
  clear-++ σ (τ ∷ l) m (p , r) q = p , clear-++ σ l m r q

  clear-of : {A B : Region} → Apart A B → (σ : Site) → region σ ⊆ A → (m : List Site) → Inside B m → Clear σ m
  clear-of h σ p []      q       = tt
  clear-of h σ p (τ ∷ m) (q , r) = (λ i a b → h i (p i a) (q i b)) , clear-of h σ p m r

  separate-++ : {A B : Region} → Apart A B → (l m : List Site) → Inside A l → Inside B m → Separate l → Separate m → Separate (l ++ m)
  separate-++ h []      m p       q u       v = v
  separate-++ h (σ ∷ l) m (p , r) q (c , u) v = clear-++ σ l m c (clear-of h σ p m q) , separate-++ h l m r q u v

  own-draw : {A : Region} (c : Bool) (σ : Site) → region σ ≡ A → Inside A (only-if-draw c σ)
  own-draw true  σ refl = (λ i r → r) , tt
  own-draw false σ e    = tt

  alone : (c : Bool) (σ : Site) → Separate (only-if-draw c σ)
  alone true  σ = tt , tt
  alone false σ = tt

inside  : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → _} {A : Region} (t : Tr Γ τ e f A) (γ : Envᴸ Γ) → Inside A (sites t γ)
inside* : {Γ Φ : Ctx} {as : Args Γ Φ} {gs : Envᴸ Γ → Envᴸ Φ} {A : Region} (ts : Tr* Γ Φ as gs A) (γ : Envᴸ Γ) → Inside A (sites* ts γ)
inside (varᵗ _ _)            γ = tt
inside (zeroᵗ _)             γ = tt
inside (sucᵗ _ t)            γ = inside t γ
inside (failᵗ _)             γ = tt
inside (pairᵗ _ t u _)       γ = both-inside (sites t γ) _ (inside t γ) (inside u γ)
inside (choiceᵗ _ _ _ _ _ _) γ = tt
inside (bindᵗ {g = g} _ t u _)   γ = both-inside (sites t γ) _ (inside t γ) (inside u (γ , g γ))
inside (callᵗ {gs = gs} _ ts t _) γ = both-inside (sites* ts γ) _ (inside* ts γ) (inside t (gs γ))
inside (recᵗ {b = b} _ _ _ _ t _ _ _ _) γ = both-inside (sites t γ) _ (inside t γ) (own-draw (counts-down b) _ refl)
inside (inᵗ h t)             γ = larger h (sites t γ) (inside t γ)
inside* εᵗ         γ = tt
inside* (ts ▹ᵗ t)  γ = both-inside (sites* ts γ) _ (inside* ts γ) (inside t γ)
inside* (in* h ts) γ = larger h (sites* ts γ) (inside* ts γ)

separate  : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → _} {A : Region} (t : Tr Γ τ e f A) (γ : Envᴸ Γ) → Separate (sites t γ)
separate* : {Γ Φ : Ctx} {as : Args Γ Φ} {gs : Envᴸ Γ → Envᴸ Φ} {A : Region} (ts : Tr* Γ Φ as gs A) (γ : Envᴸ Γ) → Separate (sites* ts γ)
separate (varᵗ _ _)            γ = tt
separate (zeroᵗ _)             γ = tt
separate (sucᵗ _ t)            γ = separate t γ
separate (failᵗ _)             γ = tt
separate (pairᵗ _ t u h)       γ = separate-++ h (sites t γ) _ (inside t γ) (inside u γ) (separate t γ) (separate u γ)
separate (choiceᵗ _ _ _ _ _ _) γ = tt
separate (bindᵗ {g = g} _ t u h)   γ = separate-++ h (sites t γ) _ (inside t γ) (inside u (γ , g γ)) (separate t γ) (separate u (γ , g γ))
separate (callᵗ {gs = gs} _ ts t h) γ = separate-++ h (sites* ts γ) _ (inside* ts γ) (inside t (gs γ)) (separate* ts γ) (separate t (gs γ))
separate (recᵗ {b = b} _ _ _ _ t _ _ _ h) γ = separate-++ h (sites t γ) _ (inside t γ) (own-draw (counts-down b) _ refl) (separate t γ) (alone (counts-down b) _)
separate (inᵗ _ t)             γ = separate t γ
separate* εᵗ                       γ = tt
separate* (_▹ᵗ_ {apart = h} ts t)  γ = separate-++ h (sites* ts γ) _ (inside* ts γ) (inside t γ) (separate* ts γ) (separate t γ)
separate* (in* _ ts)               γ = separate* ts γ
