{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15D, the comparison with total rows. Only here an answer is read out. The list
-- is that of the specification (`Rows`): the same rows in the same order, and each one as
-- often as the private unknowns can be completed. So narrowing before reading out is the
-- same as sifting afterwards, for a client that counts too.
module CA15D.Listed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language
open import CA13H.Store
open import CA13H.Brute renaming (put to choose)
open import CA13H.Enumerate using (listed; listed?; extend; same-list; passes-⇔; passes-all-⇔)
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Exact

-- What an answer lists: one row for each completion of its private unknowns.
readout : {k : Nat} → Answer k → List (Val k)
readout {k} (answer n σ r) = map (read n k r) (listed n σ)

readout? : {k : Nat} → Maybe (Answer k) → List (Val k)
readout? nothing  = []
readout? (just a) = readout a

------------------------------------------------------------------------
-- Tests that mean the same sift the same

private
  variable
    A B C : Set

  True : Bool → Set
  True b = b ≡ true

  agree : (a b : Bool) → True a ⇔ True b → a ≡ b
  agree true  b     h = sym (fst h refl)
  agree false true  h = snd h refl
  agree false false h = refl

  same-⇔ : (a b : Bool) → True (same a b) ⇔ (a ≡ b)
  same-⇔ true  true  = (λ _ → refl) , λ _ → refl
  same-⇔ true  false = (λ ()) , λ ()
  same-⇔ false true  = (λ ()) , λ ()
  same-⇔ false false = (λ _ → refl) , λ _ → refl

  &&-⇔ : (a b : Bool) → True (a && b) ⇔ (True a × True b)
  &&-⇔ true  b = (λ e → refl , e) , snd
  &&-⇔ false b = (λ ()) , λ ()

  sift-cong : (P Q : A → Bool) (xs : List A) → ((x : A) → P x ≡ Q x) → sift P xs ≡ sift Q xs
  sift-cong P Q []       h = refl
  sift-cong P Q (x ∷ xs) h = trans (cong (λ b → choose b x (sift P xs)) (h x)) (cong (choose (Q x) x) (sift-cong P Q xs h))

  sift-sift : (P Q : A → Bool) (xs : List A) → sift Q (sift P xs) ≡ sift (λ x → P x && Q x) xs
  sift-sift P Q []       = refl
  sift-sift P Q (x ∷ xs) = by (P x)
    where
    by : (b : Bool) → sift Q (choose b x (sift P xs)) ≡ choose (b && Q x) x (sift (λ x → P x && Q x) xs)
    by true  = cong (choose (Q x) x) (sift-sift P Q xs)
    by false = sift-sift P Q xs

  sift-map : (f : A → B) (Q : B → Bool) (xs : List A) → sift Q (map f xs) ≡ map f (sift (λ x → Q (f x)) xs)
  sift-map f Q []       = refl
  sift-map f Q (x ∷ xs) = by (Q (f x))
    where
    by : (b : Bool) → choose b (f x) (sift Q (map f xs)) ≡ map f (choose b x (sift (λ x → Q (f x)) xs))
    by true  = cong (f x ∷_) (sift-map f Q xs)
    by false = sift-map f Q xs

  sift-none : (xs : List A) → sift (λ _ → false) xs ≡ []
  sift-none []       = refl
  sift-none (x ∷ xs) = sift-none xs

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  each-++ : (xs ys : List A) (f : A → List B) → each (xs ++ ys) f ≡ each xs f ++ each ys f
  each-++ []       ys f = refl
  each-++ (x ∷ xs) ys f = trans (cong (f x ++_) (each-++ xs ys f)) (sym (++-assoc (f x) (each xs f) (each ys f)))

  each-each : (xs : List A) (f : A → List B) (g : B → List C) → each (each xs f) g ≡ each xs (λ x → each (f x) g)
  each-each []       f g = refl
  each-each (x ∷ xs) f g = trans (each-++ (f x) (each xs f) g) (cong (each (f x) g ++_) (each-each xs f g))

  each-cong : (xs : List A) (f g : A → List B) → ((x : A) → f x ≡ g x) → each xs f ≡ each xs g
  each-cong []       f g h = refl
  each-cong (x ∷ xs) f g h = trans (cong (_++ each xs f) (h x)) (cong (g x ++_) (each-cong xs f g h))

  each-map : (f : A → B) (g : B → List C) (xs : List A) → each (map f xs) g ≡ each xs (λ x → g (f x))
  each-map f g []       = refl
  each-map f g (x ∷ xs) = cong (g (f x) ++_) (each-map f g xs)

  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  map-each : (f : B → C) (g : A → List B) (xs : List A) → map f (each xs g) ≡ each xs (λ x → map f (g x))
  map-each f g []       = refl
  map-each f g (x ∷ xs) = trans (map-++ f (g x) (each xs g)) (cong (map f (g x) ++_) (map-each f g xs))

  map-map : (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  map-cong : (f g : A → B) → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
  map-cong f g h []       = refl
  map-cong f g h (x ∷ xs) = trans (cong (_∷ map f xs) (h x)) (cong (g x ∷_) (map-cong f g h xs))

  map-id : (xs : List A) → map (λ x → x) xs ≡ xs
  map-id []       = refl
  map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  -- Sifting first, or taking nothing for what is sifted out.
  each-sift : (P : A → Bool) (f : A → List B) (xs : List A) → each (sift P xs) f ≡ each xs (λ x → each (choose (P x) x []) f)
  each-sift P f []       = refl
  each-sift P f (x ∷ xs) = by (P x)
    where
    by : (b : Bool) → each (choose b x (sift P xs)) f ≡ each (choose b x []) f ++ each xs (λ x → each (choose (P x) x []) f)
    by true  = trans (cong (f x ++_) (each-sift P f xs)) (sym (++-assoc (f x) [] _))
    by false = each-sift P f xs

------------------------------------------------------------------------
-- A store as a test, and what it lists above given bits

fits : (n : Nat) → Val n → Bool → Maybe (Form n) → Bool
fits n ω b nothing  = true
fits n ω b (just f) = same b (val n ω f)

inside : (n : Nat) → Store n → Val n → Bool
inside zero    σ       ω       = true
inside (suc n) (σ , d) (ω , b) = inside n σ ω && fits n ω b d

inside-⇔ : (n : Nat) (σ : Store n) (ω : Val n) → (inside n σ ω ≡ true) ⇔ In n ω σ
inside-⇔ zero    σ       ω       = (λ _ → tt) , λ _ → refl
inside-⇔ (suc n) (σ , d) (ω , b) = let s = &&-⇔ (inside n σ ω) (fits n ω b d) ; h = inside-⇔ n σ ω ; t = fit d in
  (λ e → fst h (fst (fst s e)) , fst t (snd (fst s e))) , λ { (m , x) → snd s (snd h m , snd t x) }
  where
  fit : (d : Maybe (Form n)) → True (fits n ω b d) ⇔ Defined n ω b d
  fit nothing  = (λ _ → tt) , λ _ → refl
  fit (just f) = same-⇔ b (val n ω f)

private
  -- One more unknown: an open one takes both bits, and a defined one its value.
  extended : (n : Nat) (P : Val n → Bool) (d : Maybe (Form n)) (xs : List (Val n))
           → each (sift P xs) (extend n d) ≡ sift (λ { (ω , b) → P ω && fits n ω b d }) (each xs both-bits)
  extended n P d []       = refl
  extended n P d (ω ∷ xs) = pick (P ω) (sift P xs) _ (extended n P d xs)
    where
    pick : (a : Bool) (xs : List (Val n)) (ys : List (Val (suc n))) → each xs (extend n d) ≡ ys
         → each (choose a ω xs) (extend n d) ≡ choose (a && fits n ω false d) (ω , false) (choose (a && fits n ω true d) (ω , true) ys)
    pick false xs ys e = e
    pick true  xs ys e = open-or d e
      where
      bit : (v : Bool) → (ω , v) ∷ ys ≡ choose (same false v) (ω , false) (choose (same true v) (ω , true) ys)
      bit true  = refl
      bit false = refl
      open-or : (d : Maybe (Form n)) → each xs (extend n d) ≡ ys
              → (extend n d ω ++ each xs (extend n d)) ≡ choose (fits n ω false d) (ω , false) (choose (fits n ω true d) (ω , true) ys)
      open-or nothing  e = cong (λ zs → (ω , false) ∷ (ω , true) ∷ zs) e
      open-or (just f) e = trans (cong ((ω , val n ω f) ∷_) e) (bit (val n ω f))

listed-sift : (n : Nat) (σ : Store n) → listed n σ ≡ sift (inside n σ) (every n)
listed-sift zero    σ       = refl
listed-sift (suc n) (σ , d) = trans (cong (λ xs → each xs (extend n d)) (listed-sift n σ)) (extended n (inside n σ) d (every n))

-- The completions of given bits, by the entries of the fresh unknowns alone.
over : (m j : Nat) → Store (m + j) → Val j → List (Val (m + j))
over zero    j β       u = u ∷ []
over (suc m) j (β , d) u = each (over m j β u) (extend (m + j) d)

over-sift : (m j : Nat) (β : Store (m + j)) (u : Val j)
          → each (choose (inside j (given-part m j β) u) u []) (over m j β) ≡ sift (inside (m + j) β) (above m u)
over-sift zero    j β       u = by (inside j β u)
  where
  by : (b : Bool) → each (choose b u []) (λ u → u ∷ []) ≡ choose b u []
  by true  = refl
  by false = refl
over-sift (suc m) j (β , d) u =
  trans (sym (each-each (choose (inside j (given-part m j β) u) u []) (over m j β) (extend (m + j) d)))
    (trans (cong (λ xs → each xs (extend (m + j) d)) (over-sift m j β u)) (extended (m + j) (inside (m + j) β) d (above m u)))

------------------------------------------------------------------------
-- What an exact update lists

exact-list : (n : Nat) (t : Maybe (Store n)) {P : Val n → Set} (test : Val n → Bool) → Exact n t P → ((ω : Val n) → (test ω ≡ true) ⇔ P ω)
           → listed? n t ≡ sift test (every n)
exact-list n nothing  test e h = trans (sym (sift-none (every n))) (sift-cong _ _ (every n) λ ω → agree false (test ω) ((λ ()) , λ t → ⊥-elim (e ω (fst (h ω) t))))
exact-list n (just σ) test e h = trans (listed-sift n σ) (sift-cong _ _ (every n) λ ω → let i = inside-⇔ n σ ω in
  agree _ _ ((λ t → snd (h ω) (fst (e ω) (fst i t))) , λ t → snd i (snd (e ω) (fst (h ω) t))))

private
  -- An update of σ by something that can be tested sifts what σ lists.
  updated-list : (n : Nat) (σ : Store n) (t : Maybe (Store n)) {Q : Val n → Set} (test : Val n → Bool) → Exact n t (λ ω → In n ω σ × Q ω)
               → ((ω : Val n) → (test ω ≡ true) ⇔ Q ω) → listed? n t ≡ sift test (listed n σ)
  updated-list n σ t test e h = trans
    (exact-list n t (λ ω → inside n σ ω && test ω) e λ ω → let s = &&-⇔ (inside n σ ω) (test ω) ; i = inside-⇔ n σ ω in
      (λ p → fst i (fst (fst s p)) , fst (h ω) (snd (fst s p))) , λ { (p , q) → snd s (snd i p , snd (h ω) q) })
    (trans (sym (sift-sift (inside n σ) test (every n))) (cong (sift test) (sym (listed-sift n σ))))

  read-row : {n k : Nat} (r : Row n k) (t : Maybe (Store n)) → readout? (with-row n r t) ≡ map (read n k r) (listed? n t)
  read-row r nothing  = refl
  read-row r (just σ) = refl

------------------------------------------------------------------------
-- The three comparisons

run-lists : {k : Nat} (P : Program k) → readout? (run P) ≡ rows P
run-lists {k} (program n cs r) = trans (read-row r (solve n cs)) (cong (map (read n k r)) (same-list n cs))

refine-lists : {k : Nat} (c : Atom k) (a : Answer k) → readout? (refine c a) ≡ only c (readout a)
refine-lists {k} c (answer n σ r) = trans (read-row r (meet n σ (Answer-put (fst (sides c))) (Answer-put (snd (sides c)))))
  (trans (cong (map (read n k r)) (updated-list n σ _ (λ ω → passes k c (read n k r ω)) (store-refined σ r c) (λ ω → passes-⇔ k c (read n k r ω))))
    (sym (sift-map (read n k r) (passes k c) (listed n σ))))
  where
  Answer-put : Form k → Form n
  Answer-put = put r

view-lists : {j k : Nat} (s : Row j k) (a : Answer j) → readout (view s a) ≡ map (read j k s) (readout a)
view-lists {k = k} s (answer n σ r) = trans (map-cong _ _ (put-all-read k r s) (listed n σ)) (sym (map-map _ _ (listed n σ)))

private
  defined-list : {n j : Nat} (r : Row n j) (ω : Val n) (d : Maybe (Form j)) → map (λ { (ω , b) → read n j r ω , b }) (extend n (into r d) ω) ≡ extend j d (read n j r ω)
  defined-list r ω nothing  = refl
  defined-list {n} {j} r ω (just h) = cong (λ b → (read n j r ω , b) ∷ []) (put-val r ω h)

  graft-lists : (m : Nat) {n j : Nat} (β : Store (m + j)) (r : Row n j) (τ : Store n)
              → map (read (m + n) (m + j) (under m r)) (listed (m + n) (graft m β r τ)) ≡ each (map (read n j r) (listed n τ)) (over m j β)
  graft-lists zero {n} {j} β r τ = sym (alone (map (read n j r) (listed n τ)))
    where
    alone : (xs : List (Val j)) → each xs (λ u → u ∷ []) ≡ xs
    alone []       = refl
    alone (x ∷ xs) = cong (x ∷_) (alone xs)
  graft-lists (suc m) {n} {j} (β , d) r τ =
    trans (map-cong _ (λ { (ω , b) → R ω , b }) (λ { (ω , b) → under-read m r ω b }) (each ωs (extend (m + n) (into (under m r) d))))
      (trans (map-each (λ { (ω , b) → R ω , b }) (extend (m + n) (into (under m r) d)) ωs)
        (trans (each-cong ωs _ _ (λ ω → defined-list (under m r) ω d))
          (trans (sym (each-map R (extend (m + j) d) ωs))
            (trans (cong (λ xs → each xs (extend (m + j) d)) (graft-lists m β r τ)) (each-each (map (read n j r) (listed n τ)) (over m j β) (extend (m + j) d))))))
    where
    ωs = listed (m + n) (graft m β r τ)
    R  = read (m + n) (m + j) (under m r)

-- What a continuation lists for given bits.
readout-given : {j k : Nat} → Continue j k → Val j → List (Val k)
readout-given {j} {k} (continue m β s) u = map (read (m + j) k s) (sift (inside (m + j) β) (above m u))

then-lists : {j k : Nat} (a : Answer j) (N : Continue j k) → readout? (andThen a N) ≡ each (readout a) (readout-given N)
then-lists {j} {k} (answer n σ r) (continue m β s) =
  trans (by (pour j γ r σ)) (trans (cong (λ xs → map S (each (map R xs) (over m j β))) poured)
    (trans (cong (λ xs → map S (each xs (over m j β))) (sym (sift-map R (inside j γ) (listed n σ))))
      (trans (cong (map S) (trans (each-sift (inside j γ) (over m j β) (readout (answer n σ r))) (each-cong (readout (answer n σ r)) _ _ (over-sift m j β))))
        (map-each S (λ u → sift (inside (m + j) β) (above m u)) (readout (answer n σ r))))))
  where
  γ = given-part m j β
  R = read n j r
  S = read (m + j) k s
  poured : listed? n (pour j γ r σ) ≡ sift (λ ω → inside j γ (R ω)) (listed n σ)
  poured = updated-list n σ (pour j γ r σ) (λ ω → inside j γ (R ω)) (pour-exact j γ r σ) (λ ω → inside-⇔ j γ (R ω))
  by : (t : Maybe (Store n)) → readout? (on-top n r (continue m β s) t) ≡ map S (each (map R (listed? n t)) (over m j β))
  by nothing  = refl
  by (just τ) = trans (map-cong _ (λ ω → S (read (m + n) (m + j) (under m r) ω)) (put-all-read k (under m r) s) (listed (m + n) (graft m β r τ)))
    (trans (sym (map-map S (read (m + n) (m + j) (under m r)) (listed (m + n) (graft m β r τ)))) (cong (map S) (graft-lists m β r τ)))

readout-given? : {j k : Nat} → Maybe (Continue j k) → Val j → List (Val k)
readout-given? nothing  u = []
readout-given? (just M) u = readout-given M u

-- A prepared continuation lists what its program returns for these bits. If preparing it
-- finds a contradiction, the program returns nothing for any bits.
prepare-lists : {j k : Nat} (N : Next j k) (u : Val j) → readout-given? (prepare N) u ≡ rows-given N u
prepare-lists {j} {k} (next m cs s) u = by (solve (m + j) cs) (solve-exact (m + j) cs)
  where
  by : (t : Maybe (Store (m + j))) → Exact (m + j) t (λ θ → All (m + j) θ cs) → readout-given? (with-row″ m s t) u ≡ rows-given (next m cs s) u
  by nothing  x = cong (map (read (m + j) k s)) (trans (sym (sift-none (above m u))) (sift-cong _ _ (above m u) λ θ →
    agree _ _ ((λ ()) , λ t → ⊥-elim (x θ (fst (passes-all-⇔ (m + j) cs θ) t)))))
  by (just β) x = cong (map (read (m + j) k s)) (sift-cong _ _ (above m u) λ θ → let i = inside-⇔ (m + j) β θ ; p = passes-all-⇔ (m + j) cs θ in
    agree _ _ ((λ t → snd p (fst (x θ) (fst i t))) , λ t → snd i (snd (x θ) (fst p t))))

------------------------------------------------------------------------
-- All steps together: a program, a constraint from the caller, a continuation with fresh
-- unknowns, and another constraint. The left side reads out once, at the end.

_and-then_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing and-then f = nothing
just a  and-then f = f a

whole : {j k : Nat} (P : Program j) (c : Atom j) (N : Next j k) (d : Atom k)
      → readout? (((run P and-then refine c) and-then λ a → prepare N and-then andThen a) and-then refine d)
      ≡ only d (each (only c (rows P)) (rows-given N))
whole {j} {k} P c N d =
  trans (last ((run P and-then refine c) and-then λ a → prepare N and-then andThen a))
    (cong (only d) (trans (middle (run P and-then refine c)) (cong (λ xs → each xs (rows-given N)) (trans (first (run P)) (cong (only c) (run-lists P))))))
  where
  first : (t : Maybe (Answer j)) → readout? (t and-then refine c) ≡ only c (readout? t)
  first nothing  = refl
  first (just a) = refine-lists c a
  none : (xs : List (Val j)) → [] ≡ each xs (λ _ → [])
  none []       = refl
  none (x ∷ xs) = none xs
  given : (a : Answer j) (M : Maybe (Continue j k)) → readout? (M and-then andThen a) ≡ each (readout a) (readout-given? M)
  given a nothing  = none (readout a)
  given a (just M) = then-lists a M
  middle : (t : Maybe (Answer j)) → readout? (t and-then λ a → prepare N and-then andThen a) ≡ each (readout? t) (rows-given N)
  middle nothing  = refl
  middle (just a) = trans (given a (prepare N)) (each-cong (readout a) _ _ (prepare-lists N))
  last : (t : Maybe (Answer k)) → readout? (t and-then refine d) ≡ only d (readout? t)
  last nothing  = refl
  last (just a) = refine-lists d a

------------------------------------------------------------------------
-- What a bag collector loses when a private unknown is dropped: nothing if it was
-- defined, and half of each row's occurrences if it was open. So it needs this factor.

times : {k : Nat} → Bool → Val k → List (Val k)
times false v = v ∷ []
times true  v = v ∷ v ∷ []

halves : {k : Nat} → Answer k → Bool
halves (answer zero σ r)                    = false
halves (answer (suc n) (σ , just h) r)      = false
halves {k} (answer (suc n) (σ , nothing) r) with without k r
... | nothing = false
... | just s  = true

dropped-lists : {k : Nat} (a : Answer k) → readout a ≡ each (readout (drop a)) (times (halves a))
dropped-lists (answer zero σ r) = refl
dropped-lists {k} (answer (suc n) (σ , just h) r) =
  trans (map-each (read (suc n) k r) (extend n (just h)) (listed n σ))
    (trans (each-cong (listed n σ) _ _ (λ ω → cong (_∷ []) (sym (replaced-read k h r ω)))) (sym (each-map (read n k (replaced k h r)) (times false) (listed n σ))))
dropped-lists {k} (answer (suc n) (σ , nothing) r) with without k r | without-read k r
... | nothing | _ = sym (alone (map (read (suc n) k r) (each (listed n σ) both-bits)))
  where
  alone : {B : Set} (xs : List B) → each xs (λ x → x ∷ []) ≡ xs
  alone []       = refl
  alone (x ∷ xs) = cong (x ∷_) (alone xs)
... | just s  | h = trans (map-each (read (suc n) k r) both-bits (listed n σ))
    (trans (each-cong (listed n σ) _ _ (λ ω → two (h ω false) (h ω true))) (sym (each-map (read n k s) (times true) (listed n σ))))
  where
  two : {B : Set} {x y z : B} → x ≡ z → y ≡ z → x ∷ y ∷ [] ≡ z ∷ z ∷ []
  two refl refl = refl
