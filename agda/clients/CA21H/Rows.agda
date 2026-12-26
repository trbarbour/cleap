{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21H, the rows of a halted end. By CA20C each assignment to a covering word of keys
-- completes one end. Here: going on divides the assignments of each old end among its own new
-- ends, each one to exactly one place, and no other end gets any of them.
module CA21H.Rows where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; to-from ; id≅ ; _∘≅_ ; _⊎≅_ ; sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program using (map ; Bits ; Keys)
open import CA18D.Word using (Consistent)
open import CA18D.Paths using (Consistent-unique)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; ends ; endsC)
open import CA20C.Partition using (Covers ; CoversC ; Completes ; Completed ; placeC)
open import CA21H.Refine

private variable
  A B : Set

------------------------------------------------------------------------
-- What a halted end says of itself is true: its decisions are those of its route, its key is
-- open, and the word still covers what is left.

module _ {A : Set} (m : Nat) (ws : Keys m) where

  Kept : Decisions → Rich A → Set
  Kept δ₀ (r , ended _)         = ⊤
  Kept δ₀ (r , open-at δ i l u) = (δ ≡ follow δ₀ r) × ((decided i δ ≡ nothing) × CoversC nothing m ws δ i l u)

  All-kept : Decisions → List (Rich A) → Set
  All-kept δ₀ []       = ⊤
  All-kept δ₀ (e ∷ es) = Kept δ₀ e × All-kept δ₀ es

  private
    all-++ : (δ₀ : Decisions) (es fs : List (Rich A)) → All-kept δ₀ es → All-kept δ₀ fs → All-kept δ₀ (es ++ fs)
    all-++ δ₀ []       fs h       k = k
    all-++ δ₀ (e ∷ es) fs (h , j) k = h , all-++ δ₀ es fs j k

    all-step : (δ₀ : Decisions) (i : ID) (b : Bool) (es : List (Rich A)) → All-kept ((i , b) ∷ δ₀) es → All-kept δ₀ (map (add-step i b) es)
    all-step δ₀ i b []                         h       = tt
    all-step δ₀ i b ((r , ended _) ∷ es)       (h , k) = tt , all-step δ₀ i b es k
    all-step δ₀ i b ((r , open-at _ _ _ _) ∷ es) (h , k) = h , all-step δ₀ i b es k

  kept  : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → All-kept δ (rich f δ t)
  keptC : (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l u : Tree A) → decided i δ ≡ c → CoversC c m ws δ i l u → All-kept δ (richC c f δ i l u)
  kept f δ (ret v)        h = tt , tt
  kept f δ fail           h = tt , tt
  kept f δ (choice i l u) h = keptC (decided i δ) f δ i l u refl h
  keptC (just false) f       δ i l u e h           = kept f δ l h
  keptC (just true)  f       δ i l u e h           = kept f δ u h
  keptC nothing      zero    δ i l u e h           = (refl , e , h) , tt
  keptC nothing      (suc f) δ i l u e (_ , h , k) = all-++ δ (map (add-step i false) (rich f _ l)) _ (all-step δ i false _ (kept f _ l h)) (all-step δ i true _ (kept f _ u k))

  member-kept : (δ₀ : Decisions) (es : List (Rich A)) → All-kept δ₀ es → {e : Rich A} → e ∈ es → Kept δ₀ e
  member-kept δ₀ (e ∷ es) (h , k) (inl refl) = h
  member-kept δ₀ (e ∷ es) (h , k) (inr j)    = member-kept δ₀ es k j

------------------------------------------------------------------------
-- Lists of ends, member by member

private
  inverse : A ≅ B → B ≅ A
  inverse f = iso (from f) (to f) (to-from f) (from-to f)

  Some-of : (B → Set) → List B → Set
  Some-of {B} P xs = Σ B λ x → (x ∈ xs) × P x

  no-member : (P : B → Set) → Some-of P [] ≅ ⊥
  no-member P = iso (λ { (_ , () , _) }) (λ ()) (λ { (_ , () , _) }) (λ ())

  first-or : (P : B → Set) (x : B) (xs : List B) → Some-of P (x ∷ xs) ≅ (P x ⊎ Some-of P xs)
  first-or P x xs = iso (λ { (_ , inl refl , p) → inl p ; (y , inr i , p) → inr (y , i , p) }) (λ { (inl p) → x , inl refl , p ; (inr (y , i , p)) → y , inr i , p })
    (λ { (_ , inl refl , p) → refl ; (y , inr i , p) → refl }) (λ { (inl p) → refl ; (inr _) → refl })

  alone : (P : B → Set) (x : B) → P x ≅ Some-of P (x ∷ [])
  alone P x = iso (λ p → x , inl refl , p) (λ { (_ , inl refl , p) → p }) (λ _ → refl) (λ { (_ , inl refl , p) → refl })

  along : {C D : Set} (P : C → Set) (Q : D → Set) (g : B → C) (h : B → D) → ((x : B) → P (g x) ≅ Q (h x)) → (xs : List B) → Some-of P (map g xs) ≅ Some-of Q (map h xs)
  along P Q g h e []       = no-member P ∘≅ inverse (no-member Q)
  along P Q g h e (x ∷ xs) = first-or P (g x) _ ∘≅ (e x ⊎≅ along P Q g h e xs) ∘≅ inverse (first-or Q (h x) _)

  same-list : (P : B → Set) {xs ys : List B} → xs ≡ ys → Some-of P xs ≅ Some-of P ys
  same-list P refl = id≅

  follow-++ : (δ : Decisions) (r r′ : Route) → follow δ (r ++ r′) ≡ follow (follow δ r) r′
  follow-++ δ []      r′ = refl
  follow-++ δ (d ∷ r) r′ = follow-++ (d ∷ δ) r r′

  map-map : {C D : Set} (g : C → D) (h : B → C) (xs : List B) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

------------------------------------------------------------------------
-- The partition of one old end

module _ (m : Nat) (ws : Keys m) (ρ : Bits m) where

  private
    under-same : {δ δ′ : Decisions} → δ ≡ δ′ → Consistent m δ ws ρ ≅ Consistent m δ′ ws ρ
    under-same refl = id≅

  -- A row completes the old end in one way for each new end that it completes.
  divided-among : (g : Nat) (δ₀ : Decisions) (e : Rich A) → Kept m ws δ₀ e → Completes m ws δ₀ (fst e) ρ ≅ Completed m ws δ₀ (map plain (go-on g e)) ρ
  divided-among g δ₀ (r , ended o)         h           = alone _ (r , kind-of (ended o))
  divided-among g δ₀ (r , open-at δ i l u) (q , o , c) = under-same (sym q)
    ∘≅ (placeC m ws ρ nothing g δ i l u o c
    ∘≅ (same-list _ (sym (projectedC nothing g δ i l u))
    ∘≅ (along _ _ plain (λ e → plain (behind r e)) (λ e → under-same (trans (cong (λ δ → follow δ (fst e)) q) (sym (follow-++ δ₀ r (fst e))))) (richC nothing g δ i l u)
    ∘≅ same-list _ (sym (map-map plain (behind r) (richC nothing g δ i l u))))))

  -- For the ends of a search
  old-end : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → {e : Rich A} → e ∈ rich f δ t
          → Completes m ws δ (fst e) ρ ≅ Completed m ws δ (map plain (go-on g e)) ρ
  old-end f g δ t c {e} i = divided-among g δ e (member-kept m ws δ (rich f δ t) (kept m ws f δ t c) i)

  -- A row has one new end, below one old one.
  one-new-end : (g : Nat) (δ₀ : Decisions) (e : Rich A) → Kept m ws δ₀ e
              → (s t : Completed m ws δ₀ (map plain (go-on g e)) ρ) → s ≡ t
  one-new-end g δ₀ e h s t = trans (sym (to-from F s)) (trans (cong (to F) (Consistent-unique m _ ws ρ (from F s) (from F t))) (to-from F t))
    where F = divided-among g δ₀ e h
