{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19C, what a position in the runtime's list stands for. Its region is what its
-- path has read. The rows of the region are those for which the program returns the value
-- THROUGH that position: no row belongs to two positions, also if their values are equal.
module CA19C.Positions where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (search; answers)
open import CA15B.Program using (Bits; Lazy; Partial; none; run; Extends; extends-none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths; right; one-path; Followed; ended; free-none; _≤_)
open import CA15B.Link using (Keys; Distinct; tree; agree-none)
open import CA15D.Rows using (map)
open import CA19C.Noted
open import CA19C.Linked

private variable
  A : Set

private
  -- From a value's place to its path, and back
  path-of : {n : Nat} {v : A} (ps : List (Path n A)) → v ∈ map snd (successes ps) → Σ (Partial n) λ σ → (σ , answer v) ∈ ps
  path-of ((σ , answer a) ∷ ps)  (inl refl) = σ , inl refl
  path-of ((σ , answer a) ∷ ps)  (inr p)    = let τ , q = path-of ps p in τ , inr q
  path-of ((σ , failure) ∷ ps)   p          = let τ , q = path-of ps p in τ , inr q
  path-of ((σ , waiting _) ∷ ps) p          = let τ , q = path-of ps p in τ , inr q

  place-of : {n : Nat} {v : A} {σ : Partial n} (ps : List (Path n A)) → (σ , answer v) ∈ ps → v ∈ map snd (successes ps)
  place-of (_ ∷ ps)               (inl refl) = inl refl
  place-of ((_ , answer _) ∷ ps)  (inr q)    = inr (place-of ps q)
  place-of ((_ , failure) ∷ ps)   (inr q)    = place-of ps q
  place-of ((_ , waiting _) ∷ ps) (inr q)    = place-of ps q

  there-and-back : {n : Nat} {v : A} (ps : List (Path n A)) (p : v ∈ map snd (successes ps)) → place-of ps (snd (path-of ps p)) ≡ p
  there-and-back ((σ , answer a) ∷ ps)  (inl refl) = refl
  there-and-back ((σ , answer a) ∷ ps)  (inr p)    = cong inr (there-and-back ps p)
  there-and-back ((σ , failure) ∷ ps)   p          = there-and-back ps p
  there-and-back ((σ , waiting _) ∷ ps) p          = there-and-back ps p

  paired : {n : Nat} {v : A} (ps : List (Path n A)) (p : v ∈ map snd (successes ps)) → (fst (path-of ps p) , v) ∈ successes ps
  paired ((σ , answer a) ∷ ps)  (inl refl) = inl refl
  paired ((σ , answer a) ∷ ps)  (inr p)    = inr (paired ps p)
  paired ((σ , failure) ∷ ps)   p          = paired ps p
  paired ((σ , waiting _) ∷ ps) p          = paired ps p

  just-same : {x y : A} → just x ≡ just y → x ≡ y
  just-same {x = x} = cong λ { (just y) → y ; nothing → x }

module _ (n : Nat) (key : Keys n) (d : Distinct n key) (f : Nat) (t : Lazy n A) where

  private
    ps = paths n f (none n) t
    found = answers (search f [] (tree n key t))
    list≡ : found ≡ map snd (successes ps)
    list≡ = runtime-values n key d f [] (none n) (agree-none n key) t

  -- A position: a value of the runtime's list, and its place there
  Position : Set
  Position = Σ A λ v → v ∈ found

  region-at : Position → Partial n
  region-at (v , p) = fst (path-of ps (subst (v ∈_) list≡ p))

  -- It is one of the regions that are attached to the list, and beside this value.
  region-beside : (p : Position) → (region-at p , fst p) ∈ attach (regions n f (none n) t) found
  region-beside (v , p) = subst ((region-at (v , p) , v) ∈_) (sym (attached n key d f [] (none n) (agree-none n key) t)) (paired ps (subst (v ∈_) list≡ p))

  -- For every row of the region the program returns the value.
  arises : (p : Position) (ρ : Bits n) → Extends n (region-at p) ρ → run n t ρ ≡ just (fst p)
  arises (v , p) ρ x = fst (right n ρ f (none n) t (_ , answer v) (snd (path-of ps (subst (v ∈_) list≡ p))) x)

  -- A row is in the region of one position at most.
  one-position : (ρ : Bits n) (p q : Position) → Extends n (region-at p) ρ → Extends n (region-at q) ρ → p ≡ q
  one-position ρ p q x y = just-same (trans (sym (undone p x)) (trans (cong out (trans (only (followed p x)) (sym (only (followed q y))))) (undone q y)))
    where
    only = snd (one-path n f t ρ)
    followed : (p : Position) → Extends n (region-at p) ρ → Followed n ρ ps
    followed (v , p) x = (_ , answer v) , snd (path-of ps (subst (v ∈_) list≡ p)) , x
    out : Followed n ρ ps → Maybe Position
    out ((σ , answer v) , m , _)  = just (v , subst (v ∈_) (sym list≡) (place-of ps m))
    out ((σ , failure) , _)       = nothing
    out ((σ , waiting _) , _)     = nothing
    undone : (p : Position) (x : Extends n (region-at p) ρ) → out (followed p x) ≡ just p
    undone (v , p) x = cong (λ q → just (v , q)) (trans (cong (subst (v ∈_) (sym list≡)) (there-and-back ps _)) (cancel list≡ p))
      where
      cancel : {xs ys : List A} (e : xs ≡ ys) (p : v ∈ xs) → subst (v ∈_) (sym e) (subst (v ∈_) e p) ≡ p
      cancel refl p = refl

  -- With a unit of fuel for each bit, every row with a value has its position.
  has-position : n ≤ f → (ρ : Bits n) (v : A) → run n t ρ ≡ just v → Σ (v ∈ found) λ p → Extends n (region-at (v , p)) ρ
  has-position h ρ v r = by (fst (one-path n f t ρ))
    where
    at-place : (v′ : A) (e : v′ ≡ v) (σ : Partial n) → (m : (σ , answer v′) ∈ ps) → Extends n σ ρ → Σ (v ∈ found) λ p → Extends n (region-at (v , p)) ρ
    at-place v refl σ m x = p , subst (λ q → Extends n (fst (path-of ps q)) ρ) (sym (cancel list≡ (place-of ps m))) (forth ps m x)
      where
      p = subst (v ∈_) (sym list≡) (place-of ps m)
      cancel : {xs ys : List A} (e : xs ≡ ys) (p : v ∈ ys) → subst (v ∈_) e (subst (v ∈_) (sym e) p) ≡ p
      cancel refl p = refl
      forth : (ps : List (Path n A)) (m : (σ , answer v) ∈ ps) → Extends n σ ρ → Extends n (fst (path-of ps (place-of ps m))) ρ
      forth (_ ∷ ps)               (inl refl) x = x
      forth ((_ , answer _) ∷ ps)  (inr m)    x = forth ps m x
      forth ((_ , failure) ∷ ps)   (inr m)    x = forth ps m x
      forth ((_ , waiting _) ∷ ps) (inr m)    x = forth ps m x
    by : Followed n ρ ps → Σ (v ∈ found) λ p → Extends n (region-at (v , p)) ρ
    by ((σ , answer v′) , m , x)  = at-place v′ (just-same (trans (sym (fst (right n ρ f (none n) t _ m x))) r)) σ m x
    by ((σ , failure) , m , x)    = ⊥-elim (off (trans (sym (fst (right n ρ f (none n) t _ m x))) r))
      where
      off : nothing ≡ just v → ⊥
      off ()
    by ((σ , waiting u) , m , x)  = ⊥-elim (ended n f (none n) t (subst (_≤ f) (sym (free-none n)) h) _ m)
