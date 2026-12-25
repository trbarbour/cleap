{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19E, the comparison with what is really read out. Only here completions are
-- listed, by CA18C's `delivered` and by its specification.
module CA19E.Readout where

open import Kics.Base
open import Kics.Bag using (Discrete; Dec; yes; no; each; sym; trans; cong; subst; ∈-each; to; from)
open import CA13H.Language using (Val; Var; Problem; _⇔_)
open import CA13H.Store using (Form; Store; In; val; top)
open import CA13H.Brute using (sift; both-bits) renaming (put to choose)
open import CA13H.Enumerate using (listed; extend)
open import CA15C.Finite using (Once; size; size-same; inl≢inr; inr-same; val-discrete)
import CA15C.Aged
open import CA15D.Rows using (Row; read; map)
open import CA15D.Answer using (Answer; answer; without; replaced; together)
open import CA15D.Exact using (Skips; without-read; replaced-read; Instance)
open import CA15D.Listed using (readout; view-lists)
open import CA18C.Spec using (Search; Tagged; visible; filtered; expanded)
open import CA18C.Regions using (Entry; answered; contradicted; failed; stopped; tops; project)
open import CA18C.Exact using (top-part; tops-read)
open import CA18C.Whole using (tagged; tagged-rows; delivered; whole)
open import CA18H.Lists using (_*_; total; total-same; size-each; one-once)
open import CA19E.Count
open import CA19E.Factor using (listed-weight)

private
  variable
    A B : Set

  each-map : (f : A → B) {C : Set} (g : B → List C) (xs : List A) → each (map f xs) g ≡ each xs (λ x → g (f x))
  each-map f g []       = refl
  each-map f g (x ∷ xs) = cong (g (f x) ++_) (each-map f g xs)

  size-map : (f : A → B) (xs : List A) → size (map f xs) ≡ size xs
  size-map f []       = refl
  size-map f (_ ∷ xs) = cong suc (size-map f xs)

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    zero    = refl
  +-comm zero    (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  cross : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  cross a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  twice : (a : Nat) → a * 2 ≡ a + a
  twice zero    = refl
  twice (suc a) = cong suc (trans (cong suc (twice a)) (sym (+-suc a a)))

  total-++ : (g : A → Nat) (xs ys : List A) → total g (xs ++ ys) ≡ total g xs + total g ys
  total-++ g []       ys = refl
  total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (+-assoc (g x) _ _))

  total-map : (g : B → Nat) (f : A → B) (xs : List A) → total g (map f xs) ≡ total (λ x → g (f x)) xs
  total-map g f []       = refl
  total-map g f (x ∷ xs) = cong (g (f x) +_) (total-map g f xs)

  size-sift : (P : A → Bool) (xs : List A) → size (sift P xs) ≡ total (λ x → unless (P x) 1) xs
  size-sift P []       = refl
  size-sift P (x ∷ xs) = by (P x)
    where
    by : (b : Bool) → size (choose b x (sift P xs)) ≡ unless b 1 + total (λ x → unless (P x) 1) xs
    by true  = cong suc (size-sift P xs)
    by false = size-sift P xs

------------------------------------------------------------------------
-- 1. Completions

entry-size : (n k : Nat) (e : Entry n k) → size (tagged-rows n k e) ≡ completions e
entry-size n k (answered σ (answer m τ r)) = trans (size-map (tagged n k σ) _) (trans (size-map (read m (k + n) r) (listed m τ)) (listed-weight m τ))
entry-size n k (contradicted _) = refl
entry-size n k (failed _)       = refl
entry-size n k (stopped _ _ _)  = refl

-- Any account: also one that was narrowed twice, or resumed.
account-size : (n k : Nat) (es : List (Entry n k)) → size (each es (tagged-rows n k)) ≡ all-completions es
account-size n k es = trans (size-each es (tagged-rows n k)) (total-same _ _ es λ e _ → entry-size n k e)

-- The main theorem, for the readout after narrowing and for the specification, which
-- expands every completion and then filters.
delivered-size : (n k f : Nat) (cs : Problem k) (t : Search n k) → size (delivered n k f cs t) ≡ all-completions (narrowed n k f cs t)
delivered-size n k f cs t = account-size n k (narrowed n k f cs t)

specified-size : (n k f : Nat) (cs : Problem k) (t : Search n k) → size (filtered n k cs (expanded n k f t)) ≡ all-completions (narrowed n k f cs t)
specified-size n k f cs t = trans (cong size (sym (whole n k f cs t))) (delivered-size n k f cs t)

------------------------------------------------------------------------
-- 2. A test on what is seen

private
  over-defined : (m : Nat) (h : Form m) (g : Val (suc m) → Nat) (xs : List (Val m)) → total g (each xs (extend m (just h))) ≡ total (λ ω → g (ω , val m ω h)) xs
  over-defined m h g []       = refl
  over-defined m h g (ω ∷ xs) = cong (g (ω , val m ω h) +_) (over-defined m h g xs)

  over-open : (m : Nat) (g : Val (suc m) → Nat) (xs : List (Val m)) → total g (each xs both-bits) ≡ total (λ ω → g (ω , false)) xs + total (λ ω → g (ω , true)) xs
  over-open m g []       = refl
  over-open m g (ω ∷ xs) = trans (sym (+-assoc (g (ω , false)) (g (ω , true)) _))
    (trans (cong ((g (ω , false) + g (ω , true)) +_) (over-open m g xs)) (cross (g (ω , false)) (g (ω , true)) _ _))

  worth-double : {k : Nat} (P : Val k → Bool) (gs : List (Group k)) → worth P (map double gs) ≡ worth P gs + worth P gs
  worth-double P []             = refl
  worth-double P ((w , v) ∷ gs) = trans (cong (unless (P v) (w * 2) +_) (worth-double P gs)) (trans (cong (_+ (worth P gs + worth P gs)) (by (P v))) (cross (unless (P v) w) _ _ _))
    where
    by : (b : Bool) → unless b (w * 2) ≡ unless b w + unless b w
    by true  = twice w
    by false = refl

  -- The rows of a store that pass
  passing : {k : Nat} (P : Val k → Bool) (m : Nat) → Store m → Row m k → Nat
  passing {k} P m σ r = total (λ ω → unless (P (read m k r ω)) 1) (listed m σ)

  alike : {k : Nat} (P : Val k → Bool) (m : Nat) (σ : Store m) (r : Row m k) (g : Val m → Val k) → ((ω : Val m) → read m k r ω ≡ g ω)
        → passing P m σ r ≡ total (λ ω → unless (P (g ω)) 1) (listed m σ)
  alike P m σ r g h = total-same _ _ (listed m σ) λ ω _ → cong (λ v → unless (P v) 1) (h ω)

  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

groups-worth : {k : Nat} (P : Val k → Bool) (m : Nat) (σ : Store m) (r : Row m k) → worth P (groups m σ r) ≡ passing P m σ r
groups-worth P zero σ r = refl
groups-worth {k} P (suc m) (σ , just h) r = trans (groups-worth P m σ (replaced k h r))
  (trans (alike P m σ (replaced k h r) _ (replaced-read k h r)) (sym (over-defined m h _ (listed m σ))))
groups-worth {k} P (suc m) (σ , nothing) r = trans (by (without k r) (without-read k r)) (sym (over-open m _ (listed m σ)))
  where
  side : Bool → Nat
  side b = total (λ ω → unless (P (read (suc m) k r (ω , b))) 1) (listed m σ)
  by : (t : Maybe (Row m k)) → Skips k r t → worth P (groups-for m σ r t) ≡ side false + side true
  by (just s) h = trans (worth-double P (groups m σ s)) (add (half false) (half true))
    where
    half : (b : Bool) → worth P (groups m σ s) ≡ side b
    half b = trans (groups-worth P m σ s) (alike P m σ s _ λ ω → sym (h ω b))
  by nothing  _ = trans (total-++ _ (groups m σ (replaced k (false , nothing) r)) _) (add (half false) (half true))
    where
    half : (b : Bool) → worth P (groups m σ (replaced k (b , nothing) r)) ≡ side b
    half b = trans (groups-worth P m σ (replaced k (b , nothing) r)) (alike P m σ _ _ (replaced-read k (b , nothing) r))

private
  answer-worth : {k : Nat} (P : Val k → Bool) (a : Answer k) → worth P (answer-groups a) ≡ total (λ v → unless (P v) 1) (readout a)
  answer-worth P (answer m σ r) = trans (groups-worth P m σ r) (sym (total-map _ (read m _ r) (listed m σ)))

  project-lists : (n k : Nat) (a : Answer (k + n)) → readout (project n k a) ≡ map (read (k + n) k (tops n k)) (readout a)
  project-lists n k a = view-lists (tops n k) a

  entry-worth : (n k : Nat) (P : Val k → Bool) (e : Entry n k) → worth P (entry-groups n k e) ≡ size (sift (λ x → P (visible {n} x)) (tagged-rows n k e))
  entry-worth n k P (contradicted _) = refl
  entry-worth n k P (failed _)       = refl
  entry-worth n k P (stopped _ _ _)  = refl
  entry-worth n k P (answered σ a)   = trans (answer-worth P (project n k a)) (trans (cong (total _) (project-lists n k a)) (trans (total-map _ _ (readout a))
    (trans (total-same _ _ (readout a) λ w _ → cong (λ v → unless (P v) 1) (tops-read n k w))
      (sym (trans (size-sift _ (map (tagged n k σ) (readout a))) (total-map _ (tagged n k σ) (readout a)))))))

  sift-each : (P : B → Bool) (f : A → List B) (xs : List A) → sift P (each xs f) ≡ each xs (λ x → sift P (f x))
  sift-each P f []       = refl
  sift-each P f (x ∷ xs) = trans (sift-++ (f x)) (cong (sift P (f x) ++_) (sift-each P f xs))
    where
    sift-++ : (ys : List _) → sift P (ys ++ each xs f) ≡ sift P ys ++ sift P (each xs f)
    sift-++ []       = refl
    sift-++ (y ∷ ys) = trans (cong (choose (P y) y) (sift-++ ys)) (by (P y))
      where
      by : (b : Bool) → choose b y (sift P ys ++ sift P (each xs f)) ≡ choose b y (sift P ys) ++ sift P (each xs f)
      by true  = refl
      by false = refl

-- For every test, also one that no store can hold.
tested-size : (n k : Nat) (P : Val k → Bool) (es : List (Entry n k)) → size (sift (λ x → P (visible {n} x)) (each es (tagged-rows n k))) ≡ tested n k P es
tested-size n k P es = trans (cong size (sift-each _ (tagged-rows n k) es)) (trans (size-each es _) (total-same _ _ es λ e _ → sym (entry-worth n k P e)))

------------------------------------------------------------------------
-- 3. Visible results. The groups show exactly what the completions show, and one success
-- has one group for each result: no shorter enumeration of its results exists.

private
  in-map⁺ : (f : A → B) (xs : List A) {x : A} → x ∈ xs → f x ∈ map f xs
  in-map⁺ f (x ∷ xs) (inl e) = inl (cong f e)
  in-map⁺ f (x ∷ xs) (inr m) = inr (in-map⁺ f xs m)

  in-map⁻ : (f : A → B) (xs : List A) {v : B} → v ∈ map f xs → Σ A λ x → (x ∈ xs) × (f x ≡ v)
  in-map⁻ f (x ∷ xs) (inl e) = x , inl refl , e
  in-map⁻ f (x ∷ xs) (inr m) = let y , p , e = in-map⁻ f xs m in y , inr p , e

  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  doubled : {k : Nat} (gs : List (Group k)) → map snd (map double gs) ≡ map snd gs
  doubled []       = refl
  doubled (g ∷ gs) = cong (snd g ∷_) (doubled gs)

shown : {k : Nat} (m : Nat) → Store m → Row m k → List (Val k)
shown m σ r = map snd (groups m σ r)

shown-instance : {k : Nat} (m : Nat) (σ : Store m) (r : Row m k) (v : Val k) → (v ∈ shown m σ r) ⇔ Instance (answer m σ r) v
shown-instance zero σ r v = (λ { (inl e) → tt , tt , e ; (inr ()) }) , λ { (_ , _ , e) → inl e }
shown-instance {k} (suc m) (σ , just h) r v = let f , g = shown-instance m σ (replaced k h r) v in
  (λ i → let ω , p , e = f i in (ω , val m ω h) , (p , refl) , trans (sym (replaced-read k h r ω)) e) ,
  λ { ((ω , _) , (p , refl) , e) → g (ω , p , trans (replaced-read k h r ω) e) }
shown-instance {k} (suc m) (σ , nothing) r v = by (without k r) (without-read k r)
  where
  by : (t : Maybe (Row m k)) → Skips k r t → (v ∈ map snd (groups-for m σ r t)) ⇔ Instance (answer (suc m) (σ , nothing) r) v
  by (just s) h = let f , g = shown-instance m σ s v in
    (λ i → let ω , p , e = f (subst (v ∈_) (doubled (groups m σ s)) i) in (ω , false) , (p , tt) , trans (h ω false) e) ,
    λ { ((ω , b) , (p , _) , e) → subst (v ∈_) (sym (doubled (groups m σ s))) (g (ω , p , trans (sym (h ω b)) e)) }
  by nothing _ = there , back
    where
    sides = map-++ snd (groups m σ (replaced k (false , nothing) r)) (groups m σ (replaced k (true , nothing) r))
    one : (b : Bool) → v ∈ shown m σ (replaced k (b , nothing) r) → Instance (answer (suc m) (σ , nothing) r) v
    one b i = let ω , p , e = fst (shown-instance m σ (replaced k (b , nothing) r) v) i in (ω , b) , (p , tt) , trans (sym (replaced-read k (b , nothing) r ω)) e
    there : v ∈ map snd (groups-for m σ r nothing) → Instance (answer (suc m) (σ , nothing) r) v
    there i with ∈-++⁻ (shown m σ (replaced k (false , nothing) r)) (subst (v ∈_) sides i)
    ... | inl p = one false p
    ... | inr p = one true p
    in-side : (b : Bool) (ω : Val m) → In m ω σ → read (suc m) k r (ω , b) ≡ v → v ∈ shown m σ (replaced k (b , nothing) r)
    in-side b ω p e = snd (shown-instance m σ (replaced k (b , nothing) r) v) (ω , p , trans (replaced-read k (b , nothing) r ω) e)
    back : Instance (answer (suc m) (σ , nothing) r) v → v ∈ map snd (groups-for m σ r nothing)
    back ((ω , false) , (p , _) , e) = subst (v ∈_) (sym sides) (∈-++ˡ (shown m σ (replaced k (false , nothing) r)) (in-side false ω p e))
    back ((ω , true)  , (p , _) , e) = subst (v ∈_) (sym sides) (∈-++ʳ (shown m σ (replaced k (false , nothing) r)) (in-side true ω p e))

private
  snd≡ : {A B : Set} {p q : A × B} → p ≡ q → snd p ≡ snd q
  snd≡ refl = refl

  -- If the newest unknown is mentioned, its two values never show the same.
  apart : {m : Nat} (k : Nat) (r : Row (suc m) k) → without k r ≡ nothing → (ω θ : Val m) → read (suc m) k r (ω , false) ≡ read (suc m) k r (θ , true) → ⊥
  apart zero    r       ()
  apart {m} (suc k) (r , f) h ω θ e = by (without k r) refl f h (snd≡ e)
    where
    by : (t : Maybe (Row m k)) → without k r ≡ t → (f : Form (suc m)) → together t (top m f) ≡ nothing → val (suc m) (ω , false) f ≡ val (suc m) (θ , true) f → ⊥
    by nothing  q f                    _  _  = apart k r q ω θ (cong fst e)
    by (just s) q (p     , nothing)      () _
    by (just s) q (true  , just (inl _)) _  ()
    by (just s) q (false , just (inl _)) _  ()
    by (just s) q (p     , just (inr x)) () _

  once-++ : (xs ys : List A) → Once xs → Once ys → ((a : A) → a ∈ xs → a ∈ ys → ⊥) → Once (xs ++ ys)
  once-++ []       ys o o′ d = o′
  once-++ (x ∷ xs) ys o o′ d a = at
    where
    rest = once-++ xs ys (λ a p q → inr-same (o a (inr p) (inr q))) o′ (λ a p q → d a (inr p) q) a
    clash : x ≡ a → a ∈ (xs ++ ys) → ⊥
    clash e m with ∈-++⁻ xs m
    ... | inl p = inl≢inr (o a (inl e) (inr p))
    ... | inr p = d a (inl e) p
    at : (p q : a ∈ (x ∷ xs ++ ys)) → p ≡ q
    at (inl p) (inl q) = cong inl (same (o a (inl p) (inl q)))
      where
      same : _≡_ {A = (x ≡ a) ⊎ (a ∈ xs)} (inl p) (inl q) → p ≡ q
      same h = cong (λ { (inl e) → e ; (inr _) → p }) h
    at (inl p) (inr q) = ⊥-elim (clash p q)
    at (inr p) (inl q) = ⊥-elim (clash q p)
    at (inr p) (inr q) = cong inr (rest p q)

shown-once : {k : Nat} (m : Nat) (σ : Store m) (r : Row m k) → Once (shown m σ r)
shown-once {k} zero σ r = one-once (val-discrete k) _
shown-once {k} (suc m) (σ , just h) r = shown-once m σ (replaced k h r)
shown-once {k} (suc m) (σ , nothing) r = by (without k r) refl
  where
  by : (t : Maybe (Row m k)) → without k r ≡ t → Once (map snd (groups-for m σ r t))
  by (just s) _ = subst Once (sym (doubled (groups m σ s))) (shown-once m σ s)
  by nothing  h = subst Once (sym (map-++ snd (groups m σ (replaced k (false , nothing) r)) _))
    (once-++ _ _ (shown-once m σ _) (shown-once m σ _) λ v p q →
      let ω , _ , e = fst (shown-instance m σ (replaced k (false , nothing) r) v) p
          θ , _ , f = fst (shown-instance m σ (replaced k (true , nothing) r) v) q in
      apart k r h ω θ (trans (sym (replaced-read k (false , nothing) r ω)) (trans e (trans (sym f) (replaced-read k (true , nothing) r θ)))))

------------------------------------------------------------------------
-- 4. The results of a whole search, each once

-- Without repetitions; the last occurrence stays.
distinct      : Discrete A → List A → List A
distinct-with : {x : A} {xs : List A} → Dec (x ∈ xs) → List A → List A
among         : Discrete A → (x : A) (xs : List A) → Dec (x ∈ xs)
among same x []       = no λ ()
among same x (y ∷ xs) = by (same y x) (among same x xs)
  where
  by : Dec (y ≡ x) → Dec (x ∈ xs) → Dec (x ∈ (y ∷ xs))
  by (yes e) _       = yes (inl e)
  by (no _)  (yes m) = yes (inr m)
  by (no n)  (no k)  = no λ { (inl e) → n e ; (inr m) → k m }
distinct same []       = []
distinct same (x ∷ xs) = distinct-with (among same x xs) (distinct same xs)
distinct-with         (yes _) ys = ys
distinct-with {x = x} (no _)  ys = x ∷ ys

distinct-members : (same : Discrete A) (xs : List A) (a : A) → (a ∈ distinct same xs) ⇔ (a ∈ xs)
distinct-members same []       a = (λ ()) , λ ()
distinct-members same (x ∷ xs) a = by (among same x xs) (distinct-members same xs a)
  where
  by : (d : Dec (x ∈ xs)) → (a ∈ distinct same xs) ⇔ (a ∈ xs) → (a ∈ distinct-with d (distinct same xs)) ⇔ (a ∈ (x ∷ xs))
  by (yes m) (f , g) = (λ i → inr (f i)) , λ { (inl e) → g (subst (_∈ xs) e m) ; (inr i) → g i }
  by (no _)  (f , g) = (λ { (inl e) → inl e ; (inr i) → inr (f i) }) , λ { (inl e) → inl e ; (inr i) → inr (g i) }

distinct-once : (same : Discrete A) (xs : List A) → Once (distinct same xs)
distinct-once same []       = λ _ ()
distinct-once same (x ∷ xs) = by (among same x xs)
  where
  by : (d : Dec (x ∈ xs)) → Once (distinct-with d (distinct same xs))
  by (yes _) = distinct-once same xs
  by (no k)  = once-++ (x ∷ []) (distinct same xs) (one-once same x) (distinct-once same xs)
    λ { a (inl e) q → k (subst (_∈ xs) (sym e) (fst (distinct-members same xs a) q)) ; a (inr ()) q }

results : (n k : Nat) → List (Entry n k) → Nat
results n k es = size (distinct (val-discrete k) (seen n k es))

private
  readout-shown : {k : Nat} (a : Answer k) (v : Val k) → (v ∈ map snd (answer-groups a)) ⇔ (v ∈ readout a)
  readout-shown {k} (answer m σ r) v = let f , g = shown-instance m σ r v in
    (λ i → let ω , p , e = f i in subst (_∈ readout (answer m σ r)) e (in-map⁺ (read m k r) (listed m σ) (snd (lists ω) p))) ,
    λ i → let ω , p , e = in-map⁻ (read m k r) (listed m σ) i in g (ω , fst (lists ω) p , e)
    where lists = snd (CA15C.Aged.aged-lists m (just σ))

  entry-shown : (n k : Nat) (e : Entry n k) (v : Val k) → (v ∈ map snd (entry-groups n k e)) ⇔ (v ∈ map (visible {n}) (tagged-rows n k e))
  entry-shown n k (contradicted _) v = (λ i → i) , λ i → i
  entry-shown n k (failed _)       v = (λ i → i) , λ i → i
  entry-shown n k (stopped _ _ _)  v = (λ i → i) , λ i → i
  entry-shown n k (answered σ a)   v = let f , g = readout-shown (project n k a) v in
    (λ i → subst (v ∈_) same (f i)) , λ i → g (subst (v ∈_) (sym same) i)
    where
    same : readout (project n k a) ≡ map (visible {n}) (map (tagged n k σ) (readout a))
    same = trans (project-lists n k a) (go (readout a))
      where
      go : (ws : List (Val (k + n))) → map (read (k + n) k (tops n k)) ws ≡ map (visible {n}) (map (tagged n k σ) ws)
      go []       = refl
      go (w ∷ ws) = trans (cong (_∷ _) (tops-read n k w)) (cong (_ ∷_) (go ws))

seen-members : (n k : Nat) (es : List (Entry n k)) (v : Val k) → (v ∈ seen n k es) ⇔ (v ∈ map (visible {n}) (each es (tagged-rows n k)))
seen-members n k []       v = (λ ()) , λ ()
seen-members n k (e ∷ es) v = (λ i → subst (v ∈_) (sym joined) (there i)) , λ i → back (subst (v ∈_) joined i)
  where
  joined = map-++ (visible {n}) (tagged-rows n k e) (each es (tagged-rows n k))
  there : v ∈ seen n k (e ∷ es) → v ∈ (map (visible {n}) (tagged-rows n k e) ++ map (visible {n}) (each es (tagged-rows n k)))
  there i with ∈-++⁻ (map snd (entry-groups n k e)) i
  ... | inl p = ∈-++ˡ (map (visible {n}) (tagged-rows n k e)) (fst (entry-shown n k e v) p)
  ... | inr p = ∈-++ʳ (map (visible {n}) (tagged-rows n k e)) (fst (seen-members n k es v) p)
  back : v ∈ (map (visible {n}) (tagged-rows n k e) ++ map (visible {n}) (each es (tagged-rows n k))) → v ∈ seen n k (e ∷ es)
  back i with ∈-++⁻ (map (visible {n}) (tagged-rows n k e)) i
  ... | inl p = ∈-++ˡ (map snd (entry-groups n k e)) (snd (entry-shown n k e v) p)
  ... | inr p = ∈-++ʳ (map snd (entry-groups n k e)) (snd (seen-members n k es v) p)

results-size : (n k : Nat) (es : List (Entry n k)) → size (distinct (val-discrete k) (map (visible {n}) (each es (tagged-rows n k)))) ≡ results n k es
results-size n k es = size-same _ _ (distinct-once same rows) (distinct-once same (seen n k es))
  (λ v i → snd (distinct-members same (seen n k es) v) (snd (seen-members n k es v) (fst (distinct-members same rows v) i)))
  λ v i → snd (distinct-members same rows v) (fst (seen-members n k es v) (fst (distinct-members same (seen n k es) v) i))
  where
  same = val-discrete k
  rows = map (visible {n}) (each es (tagged-rows n k))
