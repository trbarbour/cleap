{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21H, the ends of a bounded search on any tree (CA20C), where a halted end keeps what
-- it takes to go on: the decisions of its path, and the open choice that it stands at. More
-- fuel replaces that end by its own ends, in its place.
module CA21H.Refine where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program using (map)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; End ; ends ; endsC ; step ; read-off ; searched)

private variable
  A B : Set

data State (A : Set) : Set where
  ended   : Maybe A → State A                                  -- a result, or `nothing` at a failure
  open-at : Decisions → ID → Tree A → Tree A → State A         -- at a choice whose key is open

Rich : Set → Set
Rich A = Route × State A

-- The tree that is left, and the decisions under which it is searched
residual : Decisions → ID → Tree A → Tree A → Decisions × Tree A
residual δ i l r = δ , choice i l r

add-step : ID → Bool → Rich A → Rich A
add-step i b (r , s) = (i , b) ∷ r , s

rich  : Nat → Decisions → Tree A → List (Rich A)
richC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List (Rich A)
rich f δ (ret v)        = ([] , ended (just v)) ∷ []
rich f δ fail           = ([] , ended nothing) ∷ []
rich f δ (choice i l r) = richC (decided i δ) f δ i l r
richC (just false) f       δ i l r = rich f δ l
richC (just true)  f       δ i l r = rich f δ r
richC nothing      zero    δ i l r = ([] , open-at δ i l r) ∷ []
richC nothing      (suc f) δ i l r = map (add-step i false) (rich f ((i , false) ∷ δ) l) ++ map (add-step i true) (rich f ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- Going on

behind : Route → Rich A → Rich A
behind r (r′ , s) = r ++ r′ , s

go-on : Nat → Rich A → List (Rich A)
go-on g (r , ended o)         = (r , ended o) ∷ []
go-on g (r , open-at δ i l u) = map (behind r) (richC nothing g δ i l u)

refine : Nat → List (Rich A) → List (Rich A)
refine g es = each es (go-on g)

------------------------------------------------------------------------
-- What is forgotten

kind-of : State A → Kind A
kind-of (ended (just v))    = won v
kind-of (ended nothing)     = lost
kind-of (open-at _ _ _ _)   = halted

plain : Rich A → End A
plain (r , s) = r , kind-of s

private
  two : {C D E : Set} (f : C → D → E) {c c′ : C} {d d′ : D} → c ≡ c′ → d ≡ d′ → f c d ≡ f c′ d′
  two f refl refl = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-nil : (xs : List A) → xs ++ [] ≡ xs
  ++-nil []       = refl
  ++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

  map-++ : (h : A → B) (xs ys : List A) → map h (xs ++ ys) ≡ map h xs ++ map h ys
  map-++ h []       ys = refl
  map-++ h (x ∷ xs) ys = cong (h x ∷_) (map-++ h xs ys)

  each-++ : (h : A → List B) (xs ys : List A) → each (xs ++ ys) h ≡ each xs h ++ each ys h
  each-++ h []       ys = refl
  each-++ h (x ∷ xs) ys = trans (cong (h x ++_) (each-++ h xs ys)) (sym (++-assoc (h x) _ _))

  map-id : (xs : List (Rich A)) → map (behind []) xs ≡ xs
  map-id []       = refl
  map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  plain-step : (i : ID) (b : Bool) (es : List (Rich A)) → map plain (map (add-step i b) es) ≡ map (step i b) (map plain es)
  plain-step i b []       = refl
  plain-step i b (e ∷ es) = cong (step i b (plain e) ∷_) (plain-step i b es)

-- The same ends as CA20C's
projected  : (f : Nat) (δ : Decisions) (t : Tree A) → map plain (rich f δ t) ≡ ends f δ t
projectedC : (m : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → map plain (richC m f δ i l r) ≡ endsC m f δ i l r
projected f δ (ret v)        = refl
projected f δ fail           = refl
projected f δ (choice i l r) = projectedC (decided i δ) f δ i l r
projectedC (just false) f       δ i l r = projected f δ l
projectedC (just true)  f       δ i l r = projected f δ r
projectedC nothing      zero    δ i l r = refl
projectedC nothing      (suc f) δ i l r = trans (map-++ plain (map (add-step i false) (rich f _ l)) _) (two _++_
  (trans (plain-step i false (rich f _ l)) (cong (map (step i false)) (projected f _ l)))
  (trans (plain-step i true (rich f _ r)) (cong (map (step i true)) (projected f _ r))))

------------------------------------------------------------------------
-- In place

private
  behind-step : (i : ID) (b : Bool) (r : Route) (xs : List (Rich A)) → map (behind ((i , b) ∷ r)) xs ≡ map (add-step i b) (map (behind r) xs)
  behind-step i b r []       = refl
  behind-step i b r (x ∷ xs) = cong (((i , b) ∷ (r ++ fst x) , snd x) ∷_) (behind-step i b r xs)

  go-on-step : (g : Nat) (i : ID) (b : Bool) (e : Rich A) → go-on g (add-step i b e) ≡ map (add-step i b) (go-on g e)
  go-on-step g i b (r , ended o)         = refl
  go-on-step g i b (r , open-at δ j l u) = behind-step i b r (richC nothing g δ j l u)

  refine-step : (g : Nat) (i : ID) (b : Bool) (es : List (Rich A)) → refine g (map (add-step i b) es) ≡ map (add-step i b) (refine g es)
  refine-step g i b []       = refl
  refine-step g i b (e ∷ es) = trans (two _++_ (go-on-step g i b e) (refine-step g i b es)) (sym (map-++ (add-step i b) (go-on g e) _))

resumed  : (f g : Nat) (δ : Decisions) (t : Tree A) → refine g (rich f δ t) ≡ rich (f + g) δ t
resumedC : (m : Maybe Bool) (f g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → refine g (richC m f δ i l r) ≡ richC m (f + g) δ i l r
resumed f g δ (ret v)        = refl
resumed f g δ fail           = refl
resumed f g δ (choice i l r) = resumedC (decided i δ) f g δ i l r
resumedC (just false) f       g δ i l r = resumed f g δ l
resumedC (just true)  f       g δ i l r = resumed f g δ r
resumedC nothing      zero    g δ i l r = trans (++-nil _) (map-id _)
resumedC nothing      (suc f) g δ i l r = trans (each-++ (go-on g) (map (add-step i false) (rich f _ l)) _) (two _++_
  (trans (refine-step g i false (rich f _ l)) (cong (map (add-step i false)) (resumed f g _ l)))
  (trans (refine-step g i true (rich f _ r)) (cong (map (add-step i true)) (resumed f g _ r))))

-- So the refined ends are CA20C's for the sum, and the runtime's search is read off them.
refined-ends : (f g : Nat) (δ : Decisions) (t : Tree A) → map plain (refine g (rich f δ t)) ≡ ends (f + g) δ t
refined-ends f g δ t = trans (cong (map plain) (resumed f g δ t)) (projected (f + g) δ t)

refined-search : (f g : Nat) (δ : Decisions) (t : Tree A) → search (f + g) δ t ≡ read-off (map plain (refine g (rich f δ t)))
refined-search f g δ t = trans (searched (f + g) δ t) (cong read-off (sym (refined-ends f g δ t)))

------------------------------------------------------------------------
-- What was finished stays, in the same order.

-- `xs` is `ys` with some members left out.
Within : List A → List A → Set
Within []       ys       = ⊤
Within (x ∷ xs) []       = ⊥
Within (x ∷ xs) (y ∷ ys) = ((x ≡ y) × Within xs ys) ⊎ Within (x ∷ xs) ys

within-skip : (zs : List A) {xs ys : List A} → Within xs ys → Within xs (zs ++ ys)
within-skip []       w = w
within-skip (z ∷ zs) {[]}     w = tt
within-skip (z ∷ zs) {x ∷ xs} w = inr (within-skip zs w)

-- The ends that won, with their routes and values
wins-at : Rich A → List (Route × A)
wins-at (r , ended (just v))  = (r , v) ∷ []
wins-at (r , ended nothing)   = []
wins-at (r , open-at _ _ _ _) = []

wins : List (Rich A) → List (Route × A)
wins es = each es wins-at

wins-stay : (g : Nat) (es : List (Rich A)) → Within (wins es) (wins (refine g es))
wins-stay g []                             = tt
wins-stay g ((r , ended (just v)) ∷ es)    = inl (refl , wins-stay g es)
wins-stay g ((r , ended nothing) ∷ es)     = wins-stay g es
wins-stay {A} g (e@(r , open-at _ _ _ _) ∷ es) = more (sym (each-++ wins-at (go-on g e) (refine g es))) (within-skip (wins (go-on g e)) (wins-stay g es))
  where
  more : {ys zs : List (Route × A)} → ys ≡ zs → Within (wins es) ys → Within (wins es) zs
  more refl w = w

wins-order : (f g : Nat) (δ : Decisions) (t : Tree A) → Within (wins (rich f δ t)) (wins (rich (f + g) δ t))
wins-order f g δ t = at (resumed f g δ t)
  where
  at : {es : List (Rich _)} → refine g (rich f δ t) ≡ es → Within (wins (rich f δ t)) (wins es)
  at refl = wins-stay g (rich f δ t)
