{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20C, how each path of a bounded search ends: with a result, at a failure, or at
-- an open draw without fuel. Every end keeps its place and the bits that its path drew. The
-- answers and the status of the search are read off these ends.
module CA20C.Ends where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; id≅ ; _∘≅_ ; Σ≅ ; ×≅ ; each ; ∈-each ; sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Order using (each-++)
open import CA19B.Plan using (Route)

private variable
  A B : Set

data Kind (A : Set) : Set where
  won    : A → Kind A
  lost   : Kind A
  halted : Kind A

-- The route holds the draws of OPEN keys only, the first one first.
End : Set → Set
End A = Route × Kind A

step : ID → Bool → End A → End A
step i b (r , k) = (i , b) ∷ r , k

ends  : Nat → Decisions → Tree A → List (End A)
endsC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List (End A)
ends f δ (ret v)        = ([] , won v) ∷ []
ends f δ fail           = ([] , lost) ∷ []
ends f δ (choice i l r) = endsC (decided i δ) f δ i l r
endsC (just false) f       δ i l r = ends f δ l
endsC (just true)  f       δ i l r = ends f δ r
endsC nothing      zero    δ i l r = ([] , halted) ∷ []
endsC nothing      (suc f) δ i l r = map (step i false) (ends f ((i , false) ∷ δ) l) ++ map (step i true) (ends f ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- The search's outcome

returned : Kind A → List A
returned (won v) = v ∷ []
returned lost    = []
returned halted  = []

end-status : Kind A → Status
end-status (won _) = exhausted
end-status lost    = exhausted
end-status halted  = cut

results : List (End A) → List A
results es = each es λ e → returned (snd e)

ends-status : List (End A) → Status
ends-status []       = exhausted
ends-status (e ∷ es) = both (end-status (snd e)) (ends-status es)

private
  results-step : (i : ID) (b : Bool) (es : List (End A)) → results (map (step i b) es) ≡ results es
  results-step i b []       = refl
  results-step i b (e ∷ es) = cong (returned (snd e) ++_) (results-step i b es)

  status-step : (i : ID) (b : Bool) (es : List (End A)) → ends-status (map (step i b) es) ≡ ends-status es
  status-step i b []       = refl
  status-step i b (e ∷ es) = cong (both (end-status (snd e))) (status-step i b es)

  both-assoc : (p q r : Status) → both (both p q) r ≡ both p (both q r)
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  status-++ : (es fs : List (End A)) → ends-status (es ++ fs) ≡ both (ends-status es) (ends-status fs)
  status-++ []       fs = refl
  status-++ (e ∷ es) fs = trans (cong (both (end-status (snd e))) (status-++ es fs)) (sym (both-assoc (end-status (snd e)) (ends-status es) (ends-status fs)))

  same : {xs ys : List A} {s t : Status} → xs ≡ ys → s ≡ t → outcome xs s ≡ outcome ys t
  same refl refl = refl

  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

read-off : List (End A) → Outcome A
read-off es = outcome (results es) (ends-status es)

searched  : (f : Nat) (δ : Decisions) (t : Tree A) → search f δ t ≡ read-off (ends f δ t)
searchedC : (m : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → searchC m f δ i l r ≡ read-off (endsC m f δ i l r)
searched f δ (ret v)        = refl
searched f δ fail           = refl
searched f δ (choice i l r) = searchedC (decided i δ) f δ i l r
searchedC (just false) f       δ i l r = searched f δ l
searchedC (just true)  f       δ i l r = searched f δ r
searchedC nothing      zero    δ i l r = refl
searchedC nothing      (suc f) δ i l r = trans (joined (searched f _ l) (searched f _ r)) (sym (trans
  (same (each-++ (λ e → returned (snd e)) ls rs) (status-++ ls rs))
  (joined (same (results-step i false l′) (status-step i false l′)) (same (results-step i true r′) (status-step i true r′)))))
  where
  l′ = ends f ((i , false) ∷ δ) l
  r′ = ends f ((i , true) ∷ δ) r
  ls = map (step i false) l′
  rs = map (step i true) r′

------------------------------------------------------------------------
-- An answer is an end with a result

outcome-of : Kind A → Maybe A
outcome-of (won v) = just v
outcome-of lost    = nothing
outcome-of halted  = nothing

-- `Yields m v` says that `m` is `just v`, by recursion on `m`
Yields : Maybe A → A → Set
Yields (just w) v = w ≡ v
Yields nothing  v = ⊥

Successful : List (End A) → A → Set
Successful {A} es v = Σ (End A) λ e → (e ∈ es) × Yields (outcome-of (snd e)) v

private
  one≅ : {w v : A} → ((w ≡ v) ⊎ ⊥) ≅ (w ≡ v)
  one≅ = iso (λ { (inl p) → p }) inl (λ { (inl p) → refl }) (λ _ → refl)

  returned≅ : (k : Kind A) {v : A} → (v ∈ returned k) ≅ Yields (outcome-of k) v
  returned≅ (won w) = one≅
  returned≅ lost    = iso (λ ()) (λ ()) (λ ()) (λ ())
  returned≅ halted  = iso (λ ()) (λ ()) (λ ()) (λ ())

successes : (es : List (End A)) {v : A} → v ∈ results es ≅ Successful es v
successes es = ∈-each es (λ e → returned (snd e)) ∘≅ Σ≅ λ e → ×≅ id≅ (returned≅ (snd e))

-- At any fuel, positions among the answers and successful ends correspond.
occurrences : (f : Nat) (δ : Decisions) (t : Tree A) {v : A} → v ∈ answers (search f δ t) ≅ Successful (ends f δ t) v
occurrences f δ t {v} = listed (cong answers (searched f δ t)) ∘≅ successes (ends f δ t)
  where
  listed : {xs ys : List _} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
  listed refl = id≅

-- The route of the path that gave an answer
path-of : (f : Nat) (δ : Decisions) (t : Tree A) {v : A} → v ∈ answers (search f δ t) → Route
path-of f δ t m = fst (fst (to (occurrences f δ t) m))

------------------------------------------------------------------------
-- An exhausted search has no halted end.

Goes-on : Kind A → Set
Goes-on halted = ⊥
Goes-on _      = ⊤

no-halt : (es : List (End A)) → Exhausted (ends-status es) → {e : End A} → e ∈ es → Goes-on (snd e)
no-halt ((r , won _) ∷ es)  x (inl refl) = tt
no-halt ((r , won _) ∷ es)  x (inr m)    = no-halt es x m
no-halt ((r , lost) ∷ es)   x (inl refl) = tt
no-halt ((r , lost) ∷ es)   x (inr m)    = no-halt es x m
no-halt ((r , halted) ∷ es) ()
