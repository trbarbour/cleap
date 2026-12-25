{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18C, the whole search. Narrowing the translated successes and then reading out
-- gives the list of the specification, tags, order and multiplicity included. A stopped
-- path can be narrowed first and get its fuel later.
module CA18C.Whole where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language using (Val; Problem; All; _⇔_)
open import CA13H.Brute using (sift; passes-all) renaming (put to choose)
open import CA13H.Enumerate using (passes-all-⇔; listed)
open import CA15B.Program using (Bits; Partial; none; run; Extends; extends-none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths; follows; one-path; right; resume; ended; free-none; Ended; _≤_)
open import CA15B.Count using (fill; filled)
open import CA15B.Later using (settle; settled)
open Kics.Bag._≅_ using (to; from)
open import CA15D.Rows using (map; read)
open import CA15D.Answer using (Answer)
open import CA15D.Listed using (readout; readout?)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Exact

private
  variable
    A B C : Set

  map-map : (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  map-cong : (f g : A → B) → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
  map-cong f g h []       = refl
  map-cong f g h (x ∷ xs) = trans (cong (_∷ map f xs) (h x)) (cong (g x ∷_) (map-cong f g h xs))

  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  each-map : (f : A → B) (g : B → List C) (xs : List A) → each (map f xs) g ≡ each xs (λ x → g (f x))
  each-map f g []       = refl
  each-map f g (x ∷ xs) = cong (g (f x) ++_) (each-map f g xs)

  map-each : (f : B → C) (g : A → List B) (xs : List A) → map f (each xs g) ≡ each xs (λ x → map f (g x))
  map-each f g []       = refl
  map-each f g (x ∷ xs) = trans (map-++ f (g x) (each xs g)) (cong (map f (g x) ++_) (map-each f g xs))

  each-cong : (f g : A → List B) → ((x : A) → f x ≡ g x) → (xs : List A) → each xs f ≡ each xs g
  each-cong f g h []       = refl
  each-cong f g h (x ∷ xs) = trans (cong (_++ each xs f) (h x)) (cong (g x ++_) (each-cong f g h xs))

  sift-++ : (P : A → Bool) (xs ys : List A) → sift P (xs ++ ys) ≡ sift P xs ++ sift P ys
  sift-++ P []       ys = refl
  sift-++ P (x ∷ xs) ys = trans (cong (choose (P x) x) (sift-++ P xs ys)) (by (P x))
    where
    by : (b : Bool) → choose b x (sift P xs ++ sift P ys) ≡ choose b x (sift P xs) ++ sift P ys
    by true  = refl
    by false = refl

  sift-each : (P : B → Bool) (f : A → List B) (xs : List A) → sift P (each xs f) ≡ each xs (λ x → sift P (f x))
  sift-each P f []       = refl
  sift-each P f (x ∷ xs) = trans (sift-++ P (f x) (each xs f)) (cong (sift P (f x) ++_) (sift-each P f xs))

  sift-map : (P : B → Bool) (f : A → B) (xs : List A) → sift P (map f xs) ≡ map f (sift (λ x → P (f x)) xs)
  sift-map P f []       = refl
  sift-map P f (x ∷ xs) = by (P (f x))
    where
    by : (b : Bool) → choose b (f x) (sift P (map f xs)) ≡ map f (choose b x (sift (λ x → P (f x)) xs))
    by true  = cong (f x ∷_) (sift-map P f xs)
    by false = sift-map P f xs

  sift-cong : (P Q : A → Bool) → ((x : A) → P x ≡ Q x) → (xs : List A) → sift P xs ≡ sift Q xs
  sift-cong P Q h []       = refl
  sift-cong P Q h (x ∷ xs) = trans (cong (λ b → choose b x (sift P xs)) (h x)) (cong (choose (Q x) x) (sift-cong P Q h xs))

------------------------------------------------------------------------
-- Reading out, with tags. The answer shows the whole row, so the completion is there.

tagged : (n k : Nat) → Partial n → Val (k + n) → Tagged n k
tagged n k σ w = σ , (bits n (bottom n k w) , top-part n k w)

tagged-rows : (n k : Nat) → Entry n k → List (Tagged n k)
tagged-rows n k (answered σ a)     = map (tagged n k σ) (readout a)
tagged-rows n k (contradicted σ)   = []
tagged-rows n k (failed σ)         = []
tagged-rows n k (stopped σ u owed) = []

delivered : (n k f : Nat) → Problem k → Search n k → List (Tagged n k)
delivered n k f cs t = each (map (narrow n k cs) (account n k f (none n) t)) (tagged-rows n k)

region-rows : (n k : Nat) (σ : Partial n) (s : Shown n k) → tagged-rows n k (answered σ (translated n k σ s)) ≡ expand n k (σ , answer s)
region-rows n k σ s = trans (cong (λ xs → map (tagged n k σ) (map (read n (k + n) (all-shown n k s)) xs)) (region-listed n σ))
  (trans (cong (map (tagged n k σ)) (map-map _ _ (fill n σ))) (trans (map-map _ _ (fill n σ)) (map-cong _ _ one (fill n σ))))
  where
  one : (ρ : Bits n) → tagged n k σ (read n (k + n) (all-shown n k s) (valuation n ρ)) ≡ (σ , (ρ , seen-under n k s ρ))
  one ρ = trans (cong (tagged n k σ) (shown-read n k s ρ))
    (trans (cong (λ ω → σ , (bits n ω , top-part n k (beside n k (seen-under n k s ρ) (valuation n ρ)))) (bottom-beside n k _ (valuation n ρ)))
      (trans (cong (λ ρ′ → σ , (ρ′ , top-part n k (beside n k (seen-under n k s ρ) (valuation n ρ)))) (bits-valuation n ρ))
        (cong (λ v → σ , (ρ , v)) (top-beside n k _ (valuation n ρ)))))

-- An entry that has any answer: narrow and read out, or read out and filter.
narrowed-rows : (n k : Nat) (cs : Problem k) (e : Entry n k) → tagged-rows n k (narrow n k cs e) ≡ filtered n k cs (tagged-rows n k e)
narrowed-rows n k cs (contradicted σ)   = refl
narrowed-rows n k cs (failed σ)         = refl
narrowed-rows n k cs (stopped σ u owed) = refl
narrowed-rows n k cs (answered σ a)     = trans (by (restrict (map (on-top n k) cs) a)) (trans (cong (map (tagged n k σ)) (restrict-lists (map (on-top n k) cs) a))
  (trans (cong (map (tagged n k σ)) (sift-cong _ _ (passes-all-top n k cs) (readout a))) (sym (sift-map _ (tagged n k σ) (readout a)))))
  where
  by : (t : Maybe (Answer (k + n))) → tagged-rows n k (answered? σ t) ≡ map (tagged n k σ) (readout? t)
  by nothing  = refl
  by (just b) = refl

entry-rows : (n k : Nat) (e : Path n (Shown n k)) → tagged-rows n k (entry n k e) ≡ expand n k e
entry-rows n k (σ , answer s)  = region-rows n k σ s
entry-rows n k (σ , failure)   = refl
entry-rows n k (σ , waiting u) = refl

-- The main theorem. The left side reads out once, after all conditions.
whole : (n k f : Nat) (cs : Problem k) (t : Search n k) → delivered n k f cs t ≡ filtered n k cs (expanded n k f t)
whole n k f cs t = trans (each-map (narrow n k cs) (tagged-rows n k) (account n k f (none n) t)) (trans (each-map (entry n k) _ ps)
  (trans (each-cong _ _ (λ e → trans (narrowed-rows n k cs (entry n k e)) (cong (filtered n k cs) (entry-rows n k e))) ps) (sym (sift-each _ (expand n k) ps))))
  where ps = paths n f (none n) t

------------------------------------------------------------------------
-- Nothing is mixed up: narrowing keeps tags, and conditions can come one after another

kept-tag : (n k : Nat) (cs : Problem k) (e : Entry n k) → tag (narrow n k cs e) ≡ tag e
kept-tag n k cs (contradicted σ)   = refl
kept-tag n k cs (failed σ)         = refl
kept-tag n k cs (stopped σ u owed) = refl
kept-tag n k cs (answered σ a)     = by (restrict (map (on-top n k) cs) a)
  where
  by : (t : Maybe (Answer (k + n))) → tag {n} {k} (answered? σ t) ≡ σ
  by nothing  = refl
  by (just b) = refl

private
  restrict-++ : {j : Nat} (cs ds : Problem j) (a : Answer j) → restrict-rest ds (restrict cs a) ≡ restrict (cs ++ ds) a
  restrict-++ []       ds a = refl
  restrict-++ (c ∷ cs) ds a = by (CA15D.Answer.refine c a)
    where
    by : (t : Maybe (Answer _)) → restrict-rest ds (restrict-rest cs t) ≡ restrict-rest (cs ++ ds) t
    by nothing  = refl
    by (just b) = restrict-++ cs ds b

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

narrow-twice : (n k : Nat) (cs ds : Problem k) (e : Entry n k) → narrow n k ds (narrow n k cs e) ≡ narrow n k (cs ++ ds) e
narrow-twice n k cs ds (contradicted σ)   = refl
narrow-twice n k cs ds (failed σ)         = refl
narrow-twice n k cs ds (stopped σ u owed) = cong (stopped σ u) (++-assoc owed cs ds)
narrow-twice n k cs ds (answered σ a)     = trans (by (restrict (map (on-top n k) cs) a))
  (cong (answered? σ) (trans (restrict-++ (map (on-top n k) cs) (map (on-top n k) ds) a) (cong (λ es → restrict es a) (sym (map-++ (on-top n k) cs ds)))))
  where
  by : (t : Maybe (Answer (k + n))) → narrow n k ds (answered? σ t) ≡ answered? σ (restrict-rest (map (on-top n k) ds) t)
  by nothing  = refl
  by (just b) = refl

------------------------------------------------------------------------
-- A stopped path: narrow now and go on later, or have the fuel at once. The accounts are
-- equal, with tags, order, failures and what is still owed.

resumed : (n k f g : Nat) (cs : Problem k) (σ : Partial n) (t : Search n k)
        → each (map (narrow n k cs) (account n k f σ t)) (onward n k g) ≡ map (narrow n k cs) (account n k (f + g) σ t)
resumed n k f g cs σ t = trans (each-map (narrow n k cs) (onward n k g) (account n k f σ t)) (trans (each-map (entry n k) _ ps)
  (trans (each-cong _ _ one ps) (trans (sym (map-each (λ e → narrow n k cs (entry n k e)) (CA15B.Regions.onward n g) ps))
    (trans (cong (map (λ e → narrow n k cs (entry n k e))) (resume n f g σ t)) (sym (map-map _ _ (paths n (f + g) σ t)))))))
  where
  ps = paths n f σ t
  one : (e : Path n (Shown n k)) → onward n k g (narrow n k cs (entry n k e)) ≡ map (λ e → narrow n k cs (entry n k e)) (CA15B.Regions.onward n g e)
  one (σ , answer s)  = by (restrict (map (on-top n k) cs) (translated n k σ s))
    where
    by : (t : Maybe (Answer (k + n))) → onward n k g (answered? σ t) ≡ answered? σ t ∷ []
    by nothing  = refl
    by (just b) = refl
  one (σ , failure)   = refl
  one (σ , waiting u) = map-map _ _ (paths n g σ u)

------------------------------------------------------------------------
-- Against the program itself: what is delivered are rows with an answer that satisfies the
-- conditions, and with enough fuel all of them, each under the tag of the one path that
-- the row follows.

private
  in-each⁺ : {v : B} (xs : List A) (f : A → List B) {x : A} → x ∈ xs → v ∈ f x → v ∈ each xs f
  in-each⁺ (x ∷ xs) f (inl refl) m = ∈-++ˡ (f x) m
  in-each⁺ (x ∷ xs) f (inr p)    m = ∈-++ʳ (f x) (in-each⁺ xs f p m)

  in-each⁻ : {v : B} (xs : List A) (f : A → List B) → v ∈ each xs f → Σ A λ x → (x ∈ xs) × (v ∈ f x)
  in-each⁻ (x ∷ xs) f m with ∈-++⁻ (f x) m
  ... | inl p = x , inl refl , p
  ... | inr p = let y , q , r = in-each⁻ xs f p in y , inr q , r

  in-map⁺ : (f : A → B) (xs : List A) {x : A} → x ∈ xs → f x ∈ map f xs
  in-map⁺ f (x ∷ xs) (inl e) = inl (cong f e)
  in-map⁺ f (x ∷ xs) (inr m) = inr (in-map⁺ f xs m)

  in-map⁻ : (f : A → B) (xs : List A) {v : B} → v ∈ map f xs → Σ A λ x → (x ∈ xs) × (f x ≡ v)
  in-map⁻ f (x ∷ xs) (inl e) = x , inl refl , e
  in-map⁻ f (x ∷ xs) (inr m) = let y , p , e = in-map⁻ f xs m in y , inr p , e

  in-sift⁺ : (P : A → Bool) (xs : List A) {x : A} → x ∈ xs → P x ≡ true → x ∈ sift P xs
  in-sift⁺ P (x ∷ xs) (inl refl) e = subst (λ b → x ∈ choose b x (sift P xs)) (sym e) (inl refl)
  in-sift⁺ P (y ∷ xs) (inr m)    e = by (P y) (in-sift⁺ P xs m e)
    where
    by : (b : Bool) {v : _} → v ∈ sift P xs → v ∈ choose b y (sift P xs)
    by true  p = inr p
    by false p = p

  in-sift⁻ : (P : A → Bool) (xs : List A) {x : A} → x ∈ sift P xs → (x ∈ xs) × (P x ≡ true)
  in-sift⁻ P (y ∷ xs) {x} m = by (P y) refl m
    where
    by : (b : Bool) → P y ≡ b → x ∈ choose b y (sift P xs) → (x ∈ (y ∷ xs)) × (P x ≡ true)
    by true  e (inl p) = inl p , trans (cong P (sym p)) e
    by true  e (inr p) = let q , r = in-sift⁻ P xs p in inr q , r
    by false e p       = let q , r = in-sift⁻ P xs p in inr q , r

-- What a delivered triple says
Good : (n k : Nat) → Problem k → Search n k → Bits n → Val k → Set
Good n k cs t ρ v = Σ (Shown n k) λ s → (run n t ρ ≡ just s) × ((seen-under n k s ρ ≡ v) × All k v cs)

module _ (n k f : Nat) (cs : Problem k) (t : Search n k) where

  private
    ps = paths n f (none n) t

  -- The path of a triple
  behind : (e : Tagged n k) → e ∈ expanded n k f t
         → Σ (Shown n k) λ s → ((fst e , answer s) ∈ ps) × (Extends n (fst e) (fst (snd e)) × (seen-under n k s (fst (snd e)) ≡ snd (snd e)))
  behind e m = by (in-each⁻ ps (expand n k) m)
    where
    by : (Σ (Path n (Shown n k)) λ p → (p ∈ ps) × (e ∈ expand n k p))
       → Σ (Shown n k) λ s → ((fst e , answer s) ∈ ps) × (Extends n (fst e) (fst (snd e)) × (seen-under n k s (fst (snd e)) ≡ snd (snd e)))
    by ((σ , answer s) , p , q) = let ρ , i , h = in-map⁻ (λ ρ → σ , (ρ , seen-under n k s ρ)) (fill n σ) q in
      s , subst (λ e → (fst e , answer s) ∈ ps) h p , subst (λ e → Extends n (fst e) (fst (snd e))) h (to (filled n σ ρ) i) , subst (λ e → seen-under n k s (fst (snd e)) ≡ snd (snd e)) h refl

  sound : (σ : Partial n) (ρ : Bits n) (v : Val k) → (σ , (ρ , v)) ∈ delivered n k f cs t → Good n k cs t ρ v
  sound σ ρ v m = let q , r = in-sift⁻ _ (expanded n k f t) (subst ((σ , (ρ , v)) ∈_) (whole n k f cs t) m) ; s , p , x , h = behind _ q in
    s , fst (right n ρ f (none n) t (σ , answer s) p x) , h , fst (passes-all-⇔ k cs v) r

  -- A row is delivered at most under one tag, that of its path.
  one-tag : (σ τ : Partial n) (ρ : Bits n) (v w : Val k) → (σ , (ρ , v)) ∈ delivered n k f cs t → (τ , (ρ , w)) ∈ delivered n k f cs t → σ ≡ τ
  one-tag σ τ ρ v w m m′ = let s , p , x , _ = path σ v m ; s′ , p′ , x′ , _ = path τ w m′ ; _ , only = one-path n f t ρ in
    cong (λ q → fst (fst q)) (trans (only (_ , p , x)) (sym (only (_ , p′ , x′))))
    where
    path : (σ : Partial n) (v : Val k) → (σ , (ρ , v)) ∈ delivered n k f cs t → _
    path σ v m = behind (σ , (ρ , v)) (fst (in-sift⁻ _ (expanded n k f t) (subst ((σ , (ρ , v)) ∈_) (whole n k f cs t) m)))

  complete : n ≤ f → (ρ : Bits n) (v : Val k) → Good n k cs t ρ v → Σ (Partial n) λ σ → (σ , (ρ , v)) ∈ delivered n k f cs t
  complete h ρ v (s , r , (e , l)) = by (fst (one-path n f t ρ))
    where
    just-same : {x y : Shown n k} → just x ≡ just y → x ≡ y
    just-same {x} e = cong (λ { (just y) → y ; nothing → x }) e
    by : (Σ (Path n (Shown n k)) λ e → (e ∈ ps) × Extends n (fst e) ρ) → Σ (Partial n) λ σ → (σ , (ρ , v)) ∈ delivered n k f cs t
    by ((σ , answer s′) , p , x) = σ , subst ((σ , (ρ , v)) ∈_) (sym (whole n k f cs t))
      (in-sift⁺ _ (expanded n k f t) (in-each⁺ ps (expand n k) p
        (subst (λ v → (σ , (ρ , v)) ∈ expand n k (σ , answer s′)) (trans (cong (λ s → seen-under n k s ρ) (just-same (trans (sym (fst (right n ρ f (none n) t _ p x))) r))) e)
          (in-map⁺ _ (fill n σ) (from (filled n σ ρ) x)))) (snd (passes-all-⇔ k cs v) l))
    by ((σ , failure) , p , x) = ⊥-elim (off (trans (sym (fst (right n ρ f (none n) t _ p x))) r))
      where
      off : {s : Shown n k} → nothing ≡ just s → ⊥
      off ()
    by ((σ , waiting u) , p , x) = ⊥-elim (ended n f (none n) t (subst (_≤ f) (sym (free-none n)) h) _ p)

-- Two successes with the same tag are at the same place: the tag names the derivation.
one-owner : (n k f : Nat) (t : Search n k) (e e′ : Path n (Shown n k)) (p : e ∈ paths n f (none n) t) (p′ : e′ ∈ paths n f (none n) t)
          → fst e ≡ fst e′ → _≡_ {A = Σ (Path n (Shown n k)) (_∈ paths n f (none n) t)} (e , p) (e′ , p′)
one-owner n k f t e e′ p p′ h = cong (λ q → fst q , fst (snd q)) (trans (only (e , p , settled n (fst e))) (sym (only (e′ , p′ , subst (λ σ → Extends n σ ρ) h (settled n (fst e))))))
  where
  ρ    = settle n (fst e)
  only = snd (one-path n f t ρ)
