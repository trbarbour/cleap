{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D: three things that hiding could change, for one alternative over any answer.
-- Existence stays. The rows stay with their multiplicity as long as the unknowns stay. If
-- those are removed, every visible row that is left loses the same factor, 2 ^ o, for o
-- local bits that the alternative left open.
module CA19D.Counts where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language using (Val; Problem; All; Sat; _is_; _≐_; _≢_; _⇔_; look; Var)
open import CA13H.Store using (Store; Form; solve; solve-exact; In)
open import CA13H.Brute using (sift; passes; passes-all; same; both-bits) renaming (put to choose)
open import CA13H.Enumerate using (extend; passes-all-⇔; count)
open import CA15B.Count using (twice^)
open import CA15D.Rows using (Row; map; read; above; rows-given)
open import CA15D.Answer hiding (one)
open import CA15D.Exact hiding (lifted; told)
open import CA15D.Listed using (readout; readout?; inside; over; over-sift; view-lists; then-lists; readout-given; readout-given?; prepare-lists; times; halves; dropped-lists)
open import CA18C.Regions using (itself; restrict)
open import CA18C.Exact using (itself-read; restrict-lists)
open import CA19D.Spec
open import CA19D.Hide
open import CA19D.Commute

private
  variable
    A B C : Set

------------------------------------------------------------------------
-- Lists

map-map : (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
map-map f g []       = refl
map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

map-cong : (f g : A → B) → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
map-cong f g h []       = refl
map-cong f g h (x ∷ xs) = cong₂ _∷_ (h x) (map-cong f g h xs)

map-id : (f : A → A) → ((x : A) → f x ≡ x) → (xs : List A) → map f xs ≡ xs
map-id f h []       = refl
map-id f h (x ∷ xs) = cong₂ _∷_ (h x) (map-id f h xs)

map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

each-cong : (f g : A → List B) → ((x : A) → f x ≡ g x) → (xs : List A) → each xs f ≡ each xs g
each-cong f g h []       = refl
each-cong f g h (x ∷ xs) = cong₂ _++_ (h x) (each-cong f g h xs)

each-map : (f : A → B) (g : B → List C) (xs : List A) → each (map f xs) g ≡ each xs (λ x → g (f x))
each-map f g []       = refl
each-map f g (x ∷ xs) = cong (g (f x) ++_) (each-map f g xs)

map-each : (f : B → C) (g : A → List B) (xs : List A) → map f (each xs g) ≡ each xs (λ x → map f (g x))
map-each f g []       = refl
map-each f g (x ∷ xs) = trans (map-++ f (g x) (each xs g)) (cong (map f (g x) ++_) (map-each f g xs))

each-++ : (xs ys : List A) (f : A → List B) → each (xs ++ ys) f ≡ each xs f ++ each ys f
each-++ []       ys f = refl
each-++ (x ∷ xs) ys f = trans (cong (f x ++_) (each-++ xs ys f)) (sym (++-assoc (f x) (each xs f) (each ys f)))

each-each : (xs : List A) (f : A → List B) (g : B → List C) → each (each xs f) g ≡ each xs (λ x → each (f x) g)
each-each []       f g = refl
each-each (x ∷ xs) f g = trans (each-++ (f x) (each xs f) g) (cong (each (f x) g ++_) (each-each xs f g))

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
-- Reindexing, by its meaning

raise-read : (m : Nat) {n j : Nat} (r : Row n j) (θ : Val (m + n)) → read (m + n) j (raise m r) θ ≡ read n j r (rest m n θ)
raise-read zero    r θ       = refl
raise-read (suc m) {j = j} r (θ , b) = trans (older-read j (raise m r) θ b) (raise-read m r θ)

look-skip : (m : Nat) {j : Nat} (θ : Val (m + j)) (x : Var j) → look (m + j) θ (skip m x) ≡ look j (rest m j θ) x
look-skip zero    θ       x = refl
look-skip (suc m) (θ , b) x = look-skip m θ x

passes-lifted : (m : Nat) {j : Nat} (cs : Problem j) (θ : Val (m + j)) → passes-all (m + j) (lifted m cs) θ ≡ passes-all j cs (rest m j θ)
passes-lifted m     []       θ = refl
passes-lifted m {j} (c ∷ cs) θ = cong₂ _&&_ (one c) (passes-lifted m cs θ)
  where
  one : (c : _) → passes (m + j) (rename (skip m) c) θ ≡ passes j c (rest m j θ)
  one (x is b) = cong (λ a → same a b) (look-skip m θ x)
  one (x ≐ y)  = cong₂ same (look-skip m θ x) (look-skip m θ y)
  one (x ≢ y)  = cong CA13H.Brute.flip (cong₂ same (look-skip m θ x) (look-skip m θ y))

------------------------------------------------------------------------
-- 1. Tagged completions: the alternative lists what the specification lists, and hiding
-- only forgets the local bits of each row

extended-lists : {j : Nat} (b : Branch j) (a : Answer j) → readout? (extended b a) ≡ each (readout a) (completions b)
extended-lists {j} b@(branch m cs) a = trans (by (prepare (opening b)))
  (each-cong _ _ (λ u → trans (prepare-lists (opening b) u) (map-id _ (itself-read (m + j)) (completions b u))) (readout a))
  where
  none : (xs : List (Val j)) → [] ≡ each xs (λ _ → [])
  none []       = refl
  none (x ∷ xs) = none xs
  by : (N : Maybe (Continue j (m + j))) → readout? (after N (andThen a)) ≡ each (readout a) (readout-given? N)
  by nothing  = none (readout a)
  by (just N) = then-lists a N

hide-lists : (m : Nat) {j : Nat} (a : Answer (m + j)) → readout (hide m a) ≡ map (rest m j) (readout a)
hide-lists m {j} a = trans (view-lists (raise m (itself j)) a) (map-cong _ _ (λ θ → trans (raise-read m (itself j) θ) (itself-read j (rest m j θ))) (readout a))

------------------------------------------------------------------------
-- 2. What is lost when the unknowns go

opens : (m : Nat) {j : Nat} → Store (m + j) → Nat
opens zero    β             = 0
opens (suc m) (β , nothing) = suc (opens m β)
opens (suc m) (β , just h)  = opens m β

opens? : (m : Nat) {j : Nat} → Maybe (Store (m + j)) → Nat
opens? m nothing  = 0
opens? m (just β) = opens m β

-- The local bits that the solved alternative leaves open. It has one number for all rows.
left-open : {j : Nat} → Branch j → Nat
left-open {j} (branch m cs) = opens? m (solve (m + j) cs)

copies : {k : Nat} → Nat → Val k → List (Val k)
copies zero    v = v ∷ []
copies (suc o) v = each (copies o v) (times true)

count-copies : {k : Nat} (o : Nat) (v : Val k) → count (copies o v) ≡ twice^ o
count-copies zero    v = refl
count-copies (suc o) v = trans (double (copies o v)) (cong₂ _+_ (count-copies o v) (count-copies o v))
  where
  +-suc : (a b : Nat) → suc (a + b) ≡ a + suc b
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)
  double : (xs : List (Val _)) → count (each xs (times true)) ≡ count xs + count xs
  double []       = refl
  double (x ∷ xs) = cong suc (trans (cong suc (double xs)) (+-suc (count xs) (count xs)))

private
  is-open : {n : Nat} → Maybe (Form n) → Bool
  is-open nothing  = true
  is-open (just _) = false

  halves-cover : {k : Nat} (b : Answer k) (d : Maybe (Form (private′ b))) → halves (cover b d) ≡ is-open d
  halves-cover     (answer n σ r) (just h) = refl
  halves-cover {k} (answer n σ r) nothing with without k (older-all k r) | without-older k r
  ... | .(just r) | refl = refl

  cover-lists : {k : Nat} (b : Answer k) (d : Maybe (Form (private′ b))) → readout (cover b d) ≡ each (readout b) (times (is-open d))
  cover-lists b d = trans (dropped-lists (cover b d)) (cong₂ (λ a h → each (readout a) (times h)) (drop-cover b d) (halves-cover b d))

  each-one : {k : Nat} (xs : List (Val k)) → each xs (times false) ≡ xs
  each-one []       = refl
  each-one (x ∷ xs) = cong (x ∷_) (each-one xs)

  more : {k n : Nat} (xs : List (Val k)) (o : Nat) (d : Maybe (Form n)) (o′ : Nat) → ((is-open d ≡ true) × (o′ ≡ suc o)) ⊎ ((is-open d ≡ false) × (o′ ≡ o))
       → each (each xs (copies o)) (times (is-open d)) ≡ each xs (copies o′)
  more xs o d o′ (inl (e , refl)) = trans (cong (λ h → each (each xs (copies o)) (times h)) e) (each-each xs (copies o) (times true))
  more xs o d o′ (inr (e , refl)) = trans (cong (λ h → each (each xs (copies o)) (times h)) e) (each-one (each xs (copies o)))

topped-lists : (m : Nat) {j n : Nat} (β : Store (m + j)) (r : Row n j) (τ : Store n)
             → readout (topped m β r τ) ≡ each (readout (answer n τ r)) (copies (opens m β))
topped-lists zero    β       r τ = sym (each-one (readout (answer _ τ r)))
topped-lists (suc m) (β , d) r τ = trans (cover-lists (topped m β r τ) (into (under m r) d))
  (trans (cong (λ xs → each xs (times (is-open (into (under m r) d)))) (topped-lists m β r τ)) (more (readout (answer _ τ r)) (opens m β) (into (under m r) d) (opens (suc m) (β , d)) (which d)))
  where
  which : (d : Maybe (Form _)) → ((is-open (into (under m r) d) ≡ true) × (opens (suc m) (β , d) ≡ suc (opens m β))) ⊎ ((is-open (into (under m r) d) ≡ false) × (opens (suc m) (β , d) ≡ opens m β))
  which nothing  = inl (refl , refl)
  which (just h) = inr (refl , refl)

-- The hidden answer lists each row of the answer without the unknowns 2 ^ o times.
hidden-lists : {j : Nat} (b : Branch j) (a : Answer j) → readout? (map? (hide (locals b)) (extended b a)) ≡ each (readout? (told b a)) (copies (left-open b))
hidden-lists {j} b@(branch m cs) (answer n σ r) = trans (cong readout? (shape b n σ r)) (by (solve (m + j) cs))
  where
  up : (β : Store (m + j)) (t : Maybe (Store n)) → readout? (map? (topped m β r) t) ≡ each (readout? (with-row n r t)) (copies (opens m β))
  up β nothing  = refl
  up β (just τ) = topped-lists m β r τ
  by : (t : Maybe (Store (m + j))) → readout? (after t λ β → map? (topped m β r) (pour j (given-part m j β) r σ))
     ≡ each (readout? (with-row n r (after t λ β → pour j (given-part m j β) r σ))) (copies (opens? m t))
  by nothing  = refl
  by (just β) = up β (pour j (given-part m j β) r σ)

-- Conditions of the caller leave the factor alone.
factor-stays : {j : Nat} (b : Branch j) (a : Answer j) (cs : Problem j)
  → readout? (after (map? (hide (locals b)) (extended b a)) (restrict cs)) ≡ each (readout? (after (told b a) (restrict cs))) (copies (left-open b))
factor-stays {j} b a cs = trans (sifted (map? (hide (locals b)) (extended b a))) (trans (cong (sift P) (hidden-lists b a))
  (trans (sift-each P (copies o) (readout? (told b a))) (trans (all-or-none (readout? (told b a))) (cong (λ xs → each xs (copies o)) (sym (sifted (told b a)))))))
  where
  P = passes-all j cs
  o = left-open b
  sifted : (t : Maybe (Answer j)) → readout? (after t (restrict cs)) ≡ sift P (readout? t)
  sifted nothing  = refl
  sifted (just x) = restrict-lists cs x
  -- All copies of a row pass, or none.
  alike : (o : Nat) (v : Val j) → sift P (copies o v) ≡ each (choose (P v) v []) (copies o)
  alike zero    v = by (P v)
    where
    by : (h : Bool) → choose h v [] ≡ each (choose h v []) (copies 0)
    by true  = refl
    by false = refl
  alike (suc o) v = trans (sift-each P (times true) (copies o v)) (trans (each-cong _ _ pair (copies o v)) (trans (sym (halfway (copies o v)))
    (trans (cong (λ xs → each xs (times true)) (alike o v)) (each-each (choose (P v) v []) (copies o) (times true)))))
    where
    pair : (w : Val j) → sift P (times true w) ≡ each (choose (P w) w []) (times true)
    pair w = by (P w)
      where
      by : (h : Bool) → choose h w (choose h w []) ≡ each (choose h w []) (times true)
      by true  = refl
      by false = refl
    halfway : (xs : List (Val j)) → each (sift P xs) (times true) ≡ each xs (λ w → each (choose (P w) w []) (times true))
    halfway []       = refl
    halfway (x ∷ xs) = by (P x)
      where
      by : (h : Bool) → each (choose h x (sift P xs)) (times true) ≡ each (choose h x []) (times true) ++ each xs (λ w → each (choose (P w) w []) (times true))
      by true  = cong (λ ys → x ∷ x ∷ ys) (halfway xs)
      by false = halfway xs
  all-or-none : (xs : List (Val j)) → each xs (λ v → sift P (copies o v)) ≡ each (sift P xs) (copies o)
  all-or-none []       = refl
  all-or-none (x ∷ xs) = trans (cong₂ _++_ (alike o x) (all-or-none xs)) (by (P x))
    where
    by : (h : Bool) → each (choose h x []) (copies o) ++ each (sift P xs) (copies o) ≡ each (choose h x (sift P xs)) (copies o)
    by true  = ++-assoc (copies o x) [] _
    by false = refl

------------------------------------------------------------------------
-- 3. Existence

-- What an alternative means on top of an answer
extended-means : {j : Nat} (b : Branch j) (a : Answer j) (θ : Val (locals b + j))
               → Instance? (extended b a) θ ⇔ (Instance a (rest (locals b) j θ) × All (locals b + j) θ (says b))
extended-means {j} (branch m cs) a θ = by (solve (m + j) cs) (solve-exact (m + j) cs)
  where
  by : (t : Maybe (Store (m + j))) → CA13H.Store.Exact (m + j) t (λ θ → All (m + j) θ cs)
     → Instance? (after (with-row″ m (itself (m + j)) t) (andThen a)) θ ⇔ (Instance a (rest m j θ) × All (m + j) θ cs)
  by nothing  e = (λ ()) , λ { (_ , l) → e θ l }
  by (just β) e = let f , g = composed a (continue m β (itself (m + j))) θ in
    (λ i → let u , x , θ′ , p , q , r = f i ; same-row = trans (sym (itself-read (m + j) θ′)) r in
      subst (Instance a) (trans (sym p) (cong (rest m j) same-row)) x , subst (λ θ → All (m + j) θ cs) same-row (fst (e θ′) q)) ,
    λ { (x , l) → g (rest m j θ , x , θ , refl , snd (e θ) l , itself-read (m + j) θ) }

hide-means : (m : Nat) {j : Nat} (a : Answer (m + j)) (v : Val j) → Instance (hide m a) v ⇔ Σ (Val (m + j)) λ θ → Instance a θ × (rest m j θ ≡ v)
hide-means m {j} a v = let f , g = viewed (raise m (itself j)) a v in
  (λ i → let θ , x , p = f i in θ , x , trans (sym (seen θ)) p) , λ { (θ , x , p) → g (θ , x , trans (seen θ) p) }
  where
  seen : (θ : Val (m + j)) → read (m + j) j (raise m (itself j)) θ ≡ rest m j θ
  seen θ = trans (raise-read m (itself j) θ) (itself-read j (rest m j θ))

drops-means : (m : Nat) {j : Nat} (a : Answer j) (v : Val j) → Instance (drops m a) v ⇔ Instance a v
drops-means zero    a v = (λ i → i) , λ i → i
drops-means (suc m) a v = let f , g = drops-means m (drop a) v ; f′ , g′ = dropped a v in (λ i → f′ (f i)) , λ i → g (g′ i)

-- Hidden, removed, or never hidden: the same visible rows are there. One is there if it
-- was there before and some local bits fit.
Fits : {j : Nat} → Branch j → Val j → Set
Fits {j} b v = Σ (Val (locals b + j)) λ θ → (rest (locals b) j θ ≡ v) × All (locals b + j) θ (says b)

hidden-means : {j : Nat} (b : Branch j) (a : Answer j) (v : Val j) → Instance? (map? (hide (locals b)) (extended b a)) v ⇔ (Instance a v × Fits b v)
hidden-means {j} b a v = by (extended b a) (extended-means b a)
  where
  m = locals b
  by : (t : Maybe (Answer (m + j))) → ((θ : Val (m + j)) → Instance? t θ ⇔ (Instance a (rest m j θ) × All (m + j) θ (says b)))
     → Instance? (map? (hide m) t) v ⇔ (Instance a v × Fits b v)
  by nothing  h = (λ ()) , λ { (x , θ , p , l) → snd (h θ) (subst (Instance a) (sym p) x , l) }
  by (just y) h = let f , g = hide-means m y v in
    (λ i → let θ , x , p = f i ; x′ , l = fst (h θ) x in subst (Instance a) p x′ , θ , p , l) ,
    λ { (x , θ , p , l) → g (θ , snd (h θ) (subst (Instance a) (sym p) x , l) , p) }

told-means : {j : Nat} (b : Branch j) (a : Answer j) (v : Val j) → Instance? (told b a) v ⇔ (Instance a v × Fits b v)
told-means {j} b a v = subst (λ t → Instance? t v ⇔ (Instance a v × Fits b v)) (removal b a) (by (extended b a) (hidden-means b a v))
  where
  m = locals b
  by : (t : Maybe (Answer (m + j))) → Instance? (map? (hide m) t) v ⇔ (Instance a v × Fits b v)
     → Instance? (map? (λ x → drops m (hide m x)) t) v ⇔ (Instance a v × Fits b v)
  by nothing  h       = h
  by (just y) (f , g) = let f′ , g′ = drops-means m (hide m y) v in (λ i → f (f′ i)) , λ p → g′ (g p)

------------------------------------------------------------------------
-- 4. The multiplicity said by total rows alone: each row of visible bits has no
-- completion in the alternative, or exactly 2 ^ o of them, with one o for all rows.

private
  constants : {j : Nat} → Val j → Row 0 j
  constants {zero}  v       = tt
  constants {suc j} (v , b) = constants v , (b , nothing)

  constants-read : {j : Nat} (v : Val j) → read 0 j (constants v) tt ≡ v
  constants-read {zero}  v       = refl
  constants-read {suc j} (v , b) = pair≡ (constants-read v) refl

uniform : {j : Nat} (b : Branch j) (v : Val j)
        → (map (rest (locals b) j) (completions b v) ≡ []) ⊎ (map (rest (locals b) j) (completions b v) ≡ copies (left-open b) v)
uniform {j} b@(branch m cs) v = by (after (solve (m + j) cs) λ β → pour j (given-part m j β) (constants v) tt) (trans (sym right) (hidden-lists b a))
  where
  a = answer 0 tt (constants v)
  alone : (xs : List (Val (m + j))) → xs ++ [] ≡ xs
  alone []       = refl
  alone (x ∷ xs) = cong (x ∷_) (alone xs)
  forget : (t : Maybe (Answer (m + j))) → readout? (map? (hide m) t) ≡ map (rest m j) (readout? t)
  forget nothing  = refl
  forget (just x) = hide-lists m x
  right : readout? (map? (hide m) (extended b a)) ≡ map (rest m j) (completions b v)
  right = trans (forget (extended b a)) (cong (map (rest m j)) (trans (extended-lists b a) (trans (alone _) (cong (completions b) (constants-read v)))))
  by : (t : Maybe (Store 0)) → map (rest m j) (completions b v) ≡ each (readout? (with-row 0 (constants v) t)) (copies (left-open b))
     → (map (rest m j) (completions b v) ≡ []) ⊎ (map (rest m j) (completions b v) ≡ copies (left-open b) v)
  by nothing  e = inl e
  by (just _) e = inr (trans e (trans (same-again (copies (left-open b) (read 0 j (constants v) tt))) (cong (copies (left-open b)) (constants-read v))))
    where
    same-again : (xs : List (Val j)) → xs ++ [] ≡ xs
    same-again []       = refl
    same-again (x ∷ xs) = cong (x ∷_) (same-again xs)
