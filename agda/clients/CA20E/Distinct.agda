{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20E, what differs in the readout. From CA19C's `one-position` alone: completions
-- with the same common bits belong to one position of the runtime's list. With CA19D's
-- local bits also distinct above fixed common ones, no completion is listed twice.
module CA20E.Distinct where

open import Kics.Base
open import Kics.Bag using (Discrete ; Dec ; yes ; no ; unique ; ∈-each ; to ; from ; from-to ; sym ; trans ; cong ; subst)
open import CA13H.Language using (Val ; Problem)
open import CA13H.Brute using (sift ; both-bits) renaming (put to choose)
open import CA15B.Program using (Bits ; Partial ; none ; Extends)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths ; one-path ; extends-unique ; _≟ᵇ_)
open import CA15B.Link using (Keys) renaming (Distinct to Distinct-keys)
open import CA15B.Count using (fill ; filled)
open import CA15C.Finite using (Once ; inl≢inr ; inr-same ; val-discrete)
open import CA15D.Rows using (map ; above)
open import CA15D.Exact using (rest)
open import CA18C.Exact using (bits ; bits-valuation ; valuation ; beside ; bottom ; bottom-beside)
open import CA18C.Spec using (seen-under)
open import CA18H.Lists using (each-once ; one-once)
open import CA19C.Positions using (Position ; region-at ; one-position)
open import CA19D.Spec using (Search ; Leaf ; locals ; Tagged ; Whole ; outer ; expand ; expanded)
import CA19D.Spec
open import CA19D.Hide using (entry)
open import CA19D.Whole using (tagged-rows ; narrowed-rows ; entry-rows)
open import CA20E.Count
open import CA20E.Readout

private variable
  A B : Set

-- The common bits of a completion, in its own order. No tag is looked at.
common : {n k : Nat} → Tagged n k → Bits n
common {n} {k} (_ , w) = bits n (bottom n k (outer w))

------------------------------------------------------------------------
-- Lists

private
  sift-in : (P : A → Bool) (xs : List A) {y : A} → y ∈ sift P xs → y ∈ xs
  sift-in P (x ∷ xs) {y} = by (P x)
    where
    by : (b : Bool) → y ∈ choose b x (sift P xs) → y ∈ (x ∷ xs)
    by true  (inl e) = inl e
    by true  (inr m) = inr (sift-in P xs m)
    by false m       = inr (sift-in P xs m)

  sift-once : (P : A → Bool) (xs : List A) → Once xs → Once (sift P xs)
  sift-once P []       o y ()
  sift-once P (x ∷ xs) o y = by (P x)
    where
    tail : Once (sift P xs)
    tail = sift-once P xs λ a p q → inr-same (o a (inr p) (inr q))
    by : (b : Bool) (p q : y ∈ choose b x (sift P xs)) → p ≡ q
    by false p       q       = tail y p q
    by true  (inl e) (inl f) = o y (inl e) (inl f) |> cong back
      where
      infixl 1 _|>_
      _|>_ : {X Y : Set} → X → (X → Y) → Y
      a |> f = f a
      back : y ∈ (x ∷ xs) → y ∈ (x ∷ sift P xs)
      back (inl e) = inl e
      back (inr _) = inl e
    by true  (inl e) (inr m) = ⊥-elim (inl≢inr (o y (inl e) (inr (sift-in P xs m))))
    by true  (inr m) (inl e) = ⊥-elim (inl≢inr (sym (o y (inr (sift-in P xs m)) (inl e))))
    by true  (inr p) (inr q) = cong inr (tail y p q)

  in-map : (g : A → B) (xs : List A) {y : B} → y ∈ map g xs → Σ A λ x → (x ∈ xs) × (g x ≡ y)
  in-map g (x ∷ xs) (inl e) = x , inl refl , e
  in-map g (x ∷ xs) (inr m) = let z , i , e = in-map g xs m in z , inr i , e

  map-once : Discrete B → (g : A → B) → ((x y : A) → g x ≡ g y → x ≡ y) → (xs : List A) → Once xs → Once (map g xs)
  map-once same g i (x ∷ xs) o y (inl e) (inl f) = cong inl (unique same e f)
  map-once same g i (x ∷ xs) o y (inl e) (inr m) = let z , j , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr j)))
  map-once same g i (x ∷ xs) o y (inr m) (inl e) = let z , j , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr j)))
  map-once same g i (x ∷ xs) o y (inr p) (inr q) = cong inr (map-once same g i xs (λ a p q → inr-same (o a (inr p) (inr q))) y p q)

  two-once : Discrete A → {a b : A} → (a ≡ b → ⊥) → Once (a ∷ b ∷ [])
  two-once same n y (inl p)        (inl q)        = cong inl (unique same p q)
  two-once same n y (inl p)        (inr (inl q))  = ⊥-elim (n (trans p (sym q)))
  two-once same n y (inl p)        (inr (inr ()))
  two-once same n y (inr (inl p))  (inl q)        = ⊥-elim (n (trans q (sym p)))
  two-once same n y (inr (inl p))  (inr (inl q))  = cong (λ e → inr (inl e)) (unique same p q)
  two-once same n y (inr (inl p))  (inr (inr ()))
  two-once same n y (inr (inr ())) _

------------------------------------------------------------------------
-- Equality of completions can be decided, so it has one proof.

  maybe-discrete : Discrete (Maybe Bool)
  maybe-discrete nothing  nothing  = yes refl
  maybe-discrete nothing  (just _) = no λ ()
  maybe-discrete (just _) nothing  = no λ ()
  maybe-discrete (just a) (just b) = by (a ≟ᵇ b)
    where
    by : Dec (a ≡ b) → Dec (just a ≡ just b)
    by (yes e) = yes (cong just e)
    by (no n)  = no λ e → n (cong (λ { (just x) → x ; nothing → a }) e)

  pair-discrete : Discrete A → Discrete B → Discrete (A × B)
  pair-discrete da db (a , b) (a′ , b′) = by (da a a′) (db b b′)
    where
    by : Dec (a ≡ a′) → Dec (b ≡ b′) → Dec ((a , b) ≡ (a′ , b′))
    by (yes refl) (yes refl) = yes refl
    by (no n)     _          = no λ e → n (cong fst e)
    by (yes _)    (no n)     = no λ e → n (cong snd e)

  partial-discrete : (n : Nat) → Discrete (Partial n)
  partial-discrete zero    _ _ = yes refl
  partial-discrete (suc n)     = pair-discrete maybe-discrete (partial-discrete n)

  nat-discrete : Discrete Nat
  nat-discrete zero    zero    = yes refl
  nat-discrete zero    (suc _) = no λ ()
  nat-discrete (suc _) zero    = no λ ()
  nat-discrete (suc a) (suc b) = by (nat-discrete a b)
    where
    by : Dec (a ≡ b) → Dec (suc a ≡ suc b)
    by (yes e) = yes (cong suc e)
    by (no n)  = no λ e → n (cong (λ { (suc x) → x ; zero → a }) e)

  same-second : {j m : Nat} {θ θ′ : Val (m + j)} → _≡_ {A = Whole j} (m , θ) (m , θ′) → θ ≡ θ′
  same-second {j} {m} {θ} {θ′} e = let p , q = split e in trans (cong (λ r → subst (λ m → Val (m + j)) r θ) (unique nat-discrete refl p)) q
    where
    split : {w : Whole j} → (m , θ) ≡ w → Σ (m ≡ fst w) λ p → subst (λ m → Val (m + j)) p θ ≡ snd w
    split refl = refl , refl

  whole-discrete : (j : Nat) → Discrete (Whole j)
  whole-discrete j (m , θ) (m′ , θ′) = by (nat-discrete m m′) θ′
    where
    by : Dec (m ≡ m′) → (θ′ : Val (m′ + j)) → Dec ((m , θ) ≡ (m′ , θ′))
    by (no n)     θ′ = no λ e → n (cong fst e)
    by (yes refl) θ′ = here (val-discrete (m + j) θ θ′)
      where
      here : Dec (θ ≡ θ′) → Dec (_≡_ {A = Whole j} (m , θ) (m , θ′))
      here (yes e) = yes (cong (m ,_) e)
      here (no n)  = no λ e → n (same-second e)

  tagged-discrete : (n k : Nat) → Discrete (Tagged n k)
  tagged-discrete n k = pair-discrete (partial-discrete n) (whole-discrete (k + n))

------------------------------------------------------------------------
-- One alternative above fixed visible bits

  above-rest : (m : Nat) {j : Nat} (v : Val j) (θ : Val (m + j)) → θ ∈ above m v → rest m j θ ≡ v
  above-rest zero    v θ       (inl e) = sym e
  above-rest (suc m) v (θ , b) i       = let ω , p , q = to (∈-each (above m v) both-bits) i in trans (cong (rest m _) (sym (parent ω q))) (above-rest m v ω p)
    where
    parent : (ω : Val _) → (θ , b) ∈ both-bits ω → ω ≡ θ
    parent ω (inl e)       = cong fst e
    parent ω (inr (inl e)) = cong fst e

  above-once : (m : Nat) {j : Nat} (v : Val j) → Once (above m v)
  above-once zero    {j} v = one-once (val-discrete j) v
  above-once (suc m) {j} v = each-once (above m v) both-bits fst origin (above-once m v) two
    where
    origin : (ω : Val (m + j)) (θ : Val (suc m + j)) → θ ∈ both-bits ω → fst θ ≡ ω
    origin ω θ (inl e)       = sym (cong fst e)
    origin ω θ (inr (inl e)) = sym (cong fst e)
    differ : (ω : Val (m + j)) → _≡_ {A = Val (suc m + j)} (ω , false) (ω , true) → ⊥
    differ ω e with cong snd e
    ... | ()
    two : (ω : Val (m + j)) → Once (both-bits ω)
    two ω = two-once (val-discrete (suc m + j)) (differ ω)

------------------------------------------------------------------------
-- One path

module _ (n k : Nat) where

  private
    rows-over : (σ : Partial n) → Leaf n k → Bits n → List (Tagged n k)
    rows-over σ (s , b) ρ = map (λ θ → σ , (locals b , θ)) (CA19D.Spec.completions b (beside n k (seen-under n k s ρ) (valuation n ρ)))

    over-common : (σ : Partial n) (l : Leaf n k) (ρ : Bits n) (x : Tagged n k) → x ∈ rows-over σ l ρ → common x ≡ ρ
    over-common σ (s , b) ρ x i = let θ , j , e = in-map _ _ i in
      trans (cong common (sym e)) (trans (cong (λ v → bits n (bottom n k v)) (above-rest (locals b) _ θ (sift-in _ _ j)))
        (trans (cong (bits n) (bottom-beside n k (seen-under n k s ρ) (valuation n ρ))) (bits-valuation n ρ)))

    over-once : (σ : Partial n) (l : Leaf n k) (ρ : Bits n) → Once (rows-over σ l ρ)
    over-once σ (s , b) ρ = map-once (tagged-discrete n k) _ (λ θ θ′ e → same-second (cong snd e)) _ (sift-once _ _ (above-once (locals b) _))

    fill-once : (σ : Partial n) → Once (fill n σ)
    fill-once σ ρ p q = trans (sym (from-to (filled n σ ρ) p)) (trans (cong (from (filled n σ ρ)) (extends-unique n σ ρ _ _)) (from-to (filled n σ ρ) q))

  -- A completion of a path has its common bits in the path's region.
  in-region : (e : Path n (Leaf n k)) (x : Tagged n k) → x ∈ expand n k e → Extends n (fst e) (common x)
  in-region (σ , answer l) x i = let ρ , j , m = to (∈-each (fill n σ) (rows-over σ l)) i in subst (Extends n σ) (sym (over-common σ l ρ x m)) (to (filled n σ ρ) j)

  path-once : (e : Path n (Leaf n k)) → Once (expand n k e)
  path-once (σ , answer l)  = each-once (fill n σ) (rows-over σ l) common (over-common σ l) (fill-once σ) (over-once σ l)
  path-once (σ , failure)   x ()
  path-once (σ , waiting u) x ()

  -- The completions of an answer, narrowed, are some of these.
  before-in : (cs : Problem k) (z : Found n k) (x : Tagged n k) → x ∈ rows-before n k cs z → x ∈ expand n k (as-path z)
  before-in cs z x i = subst (x ∈_) (entry-rows n k (as-path z)) (sift-in _ (tagged-rows n k (entry n k (as-path z))) (subst (x ∈_) (narrowed-rows n k cs (entry n k (as-path z))) i))

------------------------------------------------------------------------
-- 1. From `one-position`, and from nothing about local bits: the common bits of a
-- completion name its position in the runtime's list. The values may be equal, the tag
-- isn't asked, and the two completions may have different numbers of local bits.

module _ (n k : Nat) (key : Keys n) (d : Distinct-keys n key) (f : Nat) (t : Search n k) where

  at-position : Position n key d f t → Found n k
  at-position p = region-at n key d f t p , fst p

  one-owner : (cs : Problem k) (p q : Position n key d f t) (x y : Tagged n k) → x ∈ rows-before n k cs (at-position p) → y ∈ rows-before n k cs (at-position q)
            → common x ≡ common y → p ≡ q
  one-owner cs p q x y i j e = one-position n key d f t (common x) p q (inside p x i) (subst (Extends n (region-at n key d f t q)) (sym e) (inside q y j))
    where
    inside : (p : Position n key d f t) (x : Tagged n k) → x ∈ rows-before n k cs (at-position p) → Extends n (region-at n key d f t p) (common x)
    inside p x i = in-region n k (as-path (at-position p)) x (before-in n k cs (at-position p) x i)

------------------------------------------------------------------------
-- 2. With `above-once` for the local bits as well: the readout has no completion twice. So
-- the number is the number of different tagged completions.

  expanded-once : Once (expanded n k f t)
  expanded-once x p q = trans (sym (from-to E p)) (trans (cong (from E) (same (to E p) (to E q))) (from-to E q))
    where
    ps = paths n f (none n) t
    E = ∈-each ps (expand n k)
    same : (u v : Σ (Path n (Leaf n k)) λ e → (e ∈ ps) × (x ∈ expand n k e)) → u ≡ v
    same (e , i , a) (e′ , i′ , a′) = join (trans (only (e , i , in-region n k e x a)) (sym (only (e′ , i′ , in-region n k e′ x a′)))) a a′
      where
      only = snd (one-path n f t (common x))
      join : {u v : Σ (Path n (Leaf n k)) λ e → (e ∈ ps) × Extends n (fst e) (common x)} → u ≡ v → (a : x ∈ expand n k (fst u)) (a′ : x ∈ expand n k (fst v))
           → (fst u , fst (snd u) , a) ≡ (fst v , fst (snd v) , a′)
      join {u} refl a a′ = cong (λ a → fst u , fst (snd u) , a) (path-once n k (fst u) x a a′)

  readout-once : (cs : Problem k) → Once (readout-now n k key d f cs t)
  readout-once cs = subst Once (sym (readout-specified n k key d f cs t)) (sift-once _ _ expanded-once)
