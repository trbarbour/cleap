{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24K: the tuples of all rows in a store, once each, are 2 to the number of classes. The
-- list `image` is made for the proof only.
module CA24K.Image where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; unique ; Discrete)
open import CA13H.Language using (Val ; look ; Var ; _⇔_)
open import CA13H.Store using (Form ; Store ; In ; val ; top ; lower ; negated ; xor ; not)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (Once ; size ; val-discrete ; inl≢inr ; inr-same)
open import CA15D.Rows using (Row ; read ; map)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes

private variable
  A B : Set

nought : {w : Nat} → Form w
nought = false , nothing

------------------------------------------------------------------------
-- Rows of forms, read

private
  pair : {j : Nat} {u v : Val j} {a b : Bool} → u ≡ v → a ≡ b → _≡_ {A = Val (suc j)} (u , a) (v , b)
  pair refl refl = refl

  xor-turn : (p q b : Bool) → xor (xor p q) b ≡ xor p (xor q b)
  xor-turn false q     b     = refl
  xor-turn true  false b     = refl
  xor-turn true  true  true  = refl
  xor-turn true  true  false = refl

  -- The value of the form that stands for the newest name, negated or not
  value : (w : Nat) (ω : Val w) (p : Bool) (h : Form w) → val w ω (negated p h) ≡ xor p (val w ω h)
  value w ω p (q , nothing) = refl
  value w ω p (q , just x)  = xor-turn p q (look w ω x)

as-row-read : (w j : Nat) (s : Selection w j) (θ : Val w) → read w j (as-row w j s) θ ≡ picked w j s θ
as-row-read w zero    s       θ = refl
as-row-read w (suc j) (s , x) θ = pair (as-row-read w j s θ) refl

older-read : (w j : Nat) (h : Form w) (r : Row (suc w) j) (ω : Val w) (b : Bool) → b ≡ val w ω h → read w j (older w j h r) ω ≡ read (suc w) j r (ω , b)
older-read w zero    h r       ω b e = refl
older-read w (suc j) h (r , f) ω b e = pair (older-read w j h r ω b e) (one f)
  where
  one : (f : Form (suc w)) → val w ω (lower w h (top w f)) ≡ val (suc w) (ω , b) f
  one (p , nothing)       = refl
  one (p , just (inl _))  = trans (value w ω p h) (cong (xor p) (sym e))
  one (p , just (inr x))  = refl

------------------------------------------------------------------------
-- The other bit of a free name turns the coordinates that depend on it.

turned : (w j : Nat) → Row (suc w) j → Val j → Val j
turned w zero    r       v       = tt
turned w (suc j) (r , f) (v , b) = turned w j r v , xor (speaks w (top w f)) b

private
  turned-read : (w j : Nat) (r : Row (suc w) j) (ω : Val w) → turned w j r (read w j (older w j nought r) ω) ≡ read (suc w) j r (ω , true)
  turned-read w zero    r       ω = refl
  turned-read w (suc j) (r , f) ω = pair (turned-read w j r ω) (one f)
    where
    one : (f : Form (suc w)) → xor (speaks w (top w f)) (val w ω (lower w nought (top w f))) ≡ val (suc w) (ω , true) f
    one (p     , nothing)      = refl
    one (true  , just (inl _)) = refl
    one (false , just (inl _)) = refl
    one (p     , just (inr x)) = refl

  xor-back : (p b : Bool) → xor p (xor p b) ≡ b
  xor-back true  true  = refl
  xor-back true  false = refl
  xor-back false b     = refl

  turned-back : (w j : Nat) (r : Row (suc w) j) (v : Val j) → turned w j r (turned w j r v) ≡ v
  turned-back w zero    r       v       = refl
  turned-back w (suc j) (r , f) (v , b) = pair (turned-back w j r v) (xor-back (speaks w (top w f)) b)

  no-turn : (w j : Nat) (r : Row (suc w) j) → mentions w j r ≡ false → (v : Val j) → turned w j r v ≡ v
  no-turn w zero    r       e v       = refl
  no-turn w (suc j) (r , f) e (v , b) = by (speaks w (top w f)) refl e
    where
    by : (c : Bool) → speaks w (top w f) ≡ c → (c || mentions w j r) ≡ false → turned w (suc j) (r , f) (v , b) ≡ (v , b)
    by false d e = pair (no-turn w j r e v) (cong (λ c → xor c b) d)
    by true  d ()

  -- A coordinate that depends on the free name is the same bit in the whole first half, and
  -- the other one in the second half.
  marked : (w j : Nat) (r : Row (suc w) j) → mentions w j r ≡ true
         → Σ (Val j → Bool) λ g → Σ Bool λ c → ((ω : Val w) → g (read w j (older w j nought r) ω) ≡ c) × ((v : Val j) → g (turned w j r v) ≡ not (g v))
  marked w zero    r                    ()
  marked w (suc j) (r , (p , just (inl _))) e = snd , (xor p false , (λ ω → refl) , λ v → refl)
  marked w (suc j) (r , (p , nothing))      e = let g , c , h , t = marked w j r e in (λ v → g (fst v)) , (c , h , λ v → t (fst v))
  marked w (suc j) (r , (p , just (inr _))) e = let g , c , h , t = marked w j r e in (λ v → g (fst v)) , (c , h , λ v → t (fst v))

------------------------------------------------------------------------
-- The list

both-halves : Bool → (A → A) → List A → List A
both-halves true  g xs = xs ++ map g xs
both-halves false g xs = xs

image : (w j : Nat) → Store w → Row w j → List (Val j)
image zero    j σ             r = read zero j r tt ∷ []
image (suc w) j (σ , just h)  r = image w j σ (older w j h r)
image (suc w) j (σ , nothing) r = both-halves (mentions w j r) (turned w j r) (image w j σ (older w j nought r))

private
  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  in-map : (g : A → B) (xs : List A) {y : B} → y ∈ map g xs → Σ A λ x → (x ∈ xs) × (g x ≡ y)
  in-map g (x ∷ xs) (inl e) = x , inl refl , e
  in-map g (x ∷ xs) (inr m) = let z , i , e = in-map g xs m in z , inr i , e

  to-map : (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
  to-map g (x ∷ xs) (inl e) = inl (cong g e)
  to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

image-size : (w j : Nat) (σ : Store w) (r : Row w j) → size (image w j σ r) ≡ twice^ (classes w j σ r)
image-size zero    j σ             r = refl
image-size (suc w) j (σ , just h)  r = image-size w j σ (older w j h r)
image-size (suc w) j (σ , nothing) r = by (mentions w j r)
  where
  im = image w j σ (older w j nought r)
  c  = classes w j σ (older w j nought r)
  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl
  by : (b : Bool) → size (both-halves b (turned w j r) im) ≡ twice^ (if-seen b c)
  by true  = trans (size-++ im _) (add (image-size w j σ (older w j nought r)) (trans (size-map (turned w j r) im) (image-size w j σ (older w j nought r))))
  by false = image-size w j σ (older w j nought r)

-- Its members are the tuples of the store's rows.
Shows : (w j : Nat) → Store w → Row w j → Val j → Set
Shows w j σ r v = Σ (Val w) λ ω → In w ω σ × (read w j r ω ≡ v)

image-exact : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) → v ∈ image w j σ r ⇔ Shows w j σ r v
image-exact zero j σ r v = (λ { (inl e) → tt , tt , e }) , λ { (_ , _ , e) → inl e }
image-exact (suc w) j (σ , just h) r v =
    (λ m → let ω , i , e = fst (image-exact w j σ (older w j h r) v) m in (ω , val w ω h) , (i , refl) , trans (sym (older-read w j h r ω (val w ω h) refl)) e)
  , λ { ((ω , b) , (i , d) , e) → snd (image-exact w j σ (older w j h r) v) (ω , i , trans (older-read w j h r ω b d) e) }
image-exact (suc w) j (σ , nothing) r v = by (mentions w j r) refl
  where
  im = image w j σ (older w j nought r)
  rec = image-exact w j σ (older w j nought r)
  first : (u : Val j) → u ∈ im → Shows (suc w) j (σ , nothing) r u
  first u m = let ω , i , e = fst (rec u) m in (ω , false) , (i , tt) , trans (sym (older-read w j nought r ω false refl)) e
  from-false : (ω : Val w) → In w ω σ → read (suc w) j r (ω , false) ∈ im
  from-false ω i = snd (rec _) (ω , i , older-read w j nought r ω false refl)
  from-true : (ω : Val w) → In w ω σ → Σ (Val j) λ u → (u ∈ im) × (turned w j r u ≡ read (suc w) j r (ω , true))
  from-true ω i = read w j (older w j nought r) ω , snd (rec _) (ω , i , refl) , turned-read w j r ω
  by : (b : Bool) → mentions w j r ≡ b → v ∈ both-halves b (turned w j r) im ⇔ Shows (suc w) j (σ , nothing) r v
  by true  _ = (λ m → out (∈-++⁻ im m)) , back
    where
    out : (v ∈ im) ⊎ (v ∈ map (turned w j r) im) → Shows (suc w) j (σ , nothing) r v
    out (inl m) = first v m
    out (inr m) = let u , l , e = in-map (turned w j r) im m ; ω , i , q = fst (rec u) l in
      (ω , true) , (i , tt) , trans (sym (turned-read w j r ω)) (trans (cong (turned w j r) q) e)
    back : Shows (suc w) j (σ , nothing) r v → v ∈ (im ++ map (turned w j r) im)
    back ((ω , false) , (i , _) , e) = ∈-++ˡ im (subst (_∈ im) e (from-false ω i))
    back ((ω , true)  , (i , _) , e) = let u , l , q = from-true ω i in ∈-++ʳ im (subst (_∈ map (turned w j r) im) (trans q e) (to-map (turned w j r) im l))
  by false n = first v , back
    where
    back : Shows (suc w) j (σ , nothing) r v → v ∈ im
    back ((ω , false) , (i , _) , e) = subst (_∈ im) e (from-false ω i)
    back ((ω , true)  , (i , _) , e) = let u , l , q = from-true ω i in subst (_∈ im) (trans (sym (no-turn w j r n u)) (trans q e)) l

------------------------------------------------------------------------
-- No tuple is in it twice.

private
  not-own : (b : Bool) → b ≡ not b → ⊥
  not-own true  ()
  not-own false ()

  map-once : Discrete B → (g : A → B) → ((x y : A) → g x ≡ g y → x ≡ y) → (xs : List A) → Once xs → Once (map g xs)
  map-once d g i (x ∷ xs) o y (inl e) (inl f) = cong inl (unique d e f)
  map-once d g i (x ∷ xs) o y (inl e) (inr m) = let z , k , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr k)))
  map-once d g i (x ∷ xs) o y (inr m) (inl e) = let z , k , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr k)))
  map-once d g i (x ∷ xs) o y (inr p) (inr q) = cong inr (map-once d g i xs (λ a p q → inr-same (o a (inr p) (inr q))) y p q)

  apart-once : (xs ys : List A) → Once xs → Once ys → ((a : A) → a ∈ xs → a ∈ ys → ⊥) → Once (xs ++ ys)
  apart-once []       ys o u n a p q = u a p q
  apart-once (x ∷ xs) ys o u n a (inl p) (inl q) = let e = o a (inl p) (inl q) in cong inl (inl-same e)
    where
    inl-same : {P Q : Set} {p q : P} → _≡_ {A = P ⊎ Q} (inl p) (inl q) → p ≡ q
    inl-same {p = p} e = cong (λ { (inl r) → r ; (inr _) → p }) e
  apart-once (x ∷ xs) ys o u n a (inl p) (inr q) = ⊥-elim (split p (∈-++⁻ xs q))
    where
    split : x ≡ a → (a ∈ xs) ⊎ (a ∈ ys) → ⊥
    split p (inl m) = inl≢inr (o a (inl p) (inr m))
    split p (inr m) = n a (inl p) m
  apart-once (x ∷ xs) ys o u n a (inr q) (inl p) = ⊥-elim (split p (∈-++⁻ xs q))
    where
    split : x ≡ a → (a ∈ xs) ⊎ (a ∈ ys) → ⊥
    split p (inl m) = inl≢inr (o a (inl p) (inr m))
    split p (inr m) = n a (inl p) m
  apart-once (x ∷ xs) ys o u n a (inr p) (inr q) = cong inr (apart-once xs ys (λ a p q → inr-same (o a (inr p) (inr q))) u (λ a i k → n a (inr i) k) a p q)

image-once : (w j : Nat) (σ : Store w) (r : Row w j) → Once (image w j σ r)
image-once zero    j σ             r v (inl p) (inl q)  = cong inl (unique (val-discrete j) p q)
image-once zero    j σ             r v (inl p) (inr ())
image-once zero    j σ             r v (inr ()) q
image-once (suc w) j (σ , just h)  r = image-once w j σ (older w j h r)
image-once (suc w) j (σ , nothing) r = by (mentions w j r) refl
  where
  im = image w j σ (older w j nought r)
  once = image-once w j σ (older w j nought r)
  by : (b : Bool) → mentions w j r ≡ b → Once (both-halves b (turned w j r) im)
  by false _ = once
  by true  m = apart-once im (map (turned w j r) im) once
    (map-once (val-discrete j) (turned w j r) (λ u v e → trans (sym (turned-back w j r u)) (trans (cong (turned w j r) e) (turned-back w j r v))) im once) apart
    where
    apart : (v : Val j) → v ∈ im → v ∈ map (turned w j r) im → ⊥
    apart v p q = let g , c , h , t = marked w j r m ; u , l , e = in-map (turned w j r) im q
                      same-bit = λ u (l : u ∈ im) → let ω , _ , a = fst (image-exact w j σ (older w j nought r) u) l in trans (sym (cong g a)) (h ω)
                  in not-own (g u) (trans (same-bit u l) (trans (sym (same-bit v p)) (trans (sym (cong g e)) (t u))))
