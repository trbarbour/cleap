{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, the reference with a label on each answer: the decisions of the two draws, the first one
-- first. Without its labels it is CA12D's reference (`unlabelled`), so the labels only name what is there.
module CA14F.Occurrences where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; answers; both; join; _≤_; ≤-refl; ≤-suc)
open import CA10F.Closed using (walk; single)
open import CA12D.Numbers
open import CA12D.Interval using (Payment; Solution; interval; found)
open import CA12D.Replay using (select; reference; positive; charge; affordable; filter; reference-answers; ∈-filter)
open import CA14F.Lists

private variable
  A B : Set

-- `false` takes the number in hand and `true` goes on below it, as left and right do in a search.
Label : Set
Label = List Bool

Labelled : Set → Set
Labelled A = Label × A

mapᴼ : (A → B) → Outcome A → Outcome B
mapᴼ f (outcome xs s) = outcome (map f xs) s

extend : Bool → Labelled A → Labelled A
extend d (l , a) = d ∷ l , a

draw : Nat → Nat → (Nat → Nat → Outcome (Labelled A)) → Outcome (Labelled A)
draw f       zero    K = K zero f
draw zero    (suc m) K = outcome [] cut
draw (suc f) (suc m) K = join (mapᴼ (extend false) (K (suc m) f)) (mapᴼ (extend true) (draw f m K))

unnamed : Outcome A → Outcome (Labelled A)
unnamed = mapᴼ ([] ,_)

labelled : (t b c fuel : Nat) → Outcome (Labelled Payment)
labelled t b c fuel = draw fuel b λ x left → draw left c λ y _ → unnamed (select (x + twice y == t) (x , y))

------------------------------------------------------------------------
-- Without the labels

private
  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  map-snd : (d : Bool) (xs : List (Labelled A)) → map snd (map (extend d) xs) ≡ map snd xs
  map-snd d []       = refl
  map-snd d (x ∷ xs) = cong (snd x ∷_) (map-snd d xs)

  joined : (o o′ : Outcome (Labelled A)) {p p′ : Outcome A} → mapᴼ snd o ≡ p → mapᴼ snd o′ ≡ p′
         → mapᴼ snd (join (mapᴼ (extend false) o) (mapᴼ (extend true) o′)) ≡ join p p′
  joined (outcome xs s) (outcome ys s′) refl refl = cong (λ zs → outcome zs (both s s′))
    (trans (map-++ snd (map (extend false) xs) (map (extend true) ys)) (two (map-snd false xs) (map-snd true ys)))
    where
    two : {as as′ bs bs′ : List A} → as ≡ as′ → bs ≡ bs′ → as ++ bs ≡ as′ ++ bs′
    two refl refl = refl

  drawn : (f m : Nat) (K : Nat → Nat → Outcome (Labelled A)) (K′ : Nat → Nat → Outcome A)
        → ((x g : Nat) → mapᴼ snd (K x g) ≡ K′ x g) → mapᴼ snd (draw f m K) ≡ walk f m K′
  drawn f       zero    K K′ h = h zero f
  drawn zero    (suc m) K K′ h = refl
  drawn (suc f) (suc m) K K′ h = joined (K (suc m) f) (draw f m K) (h (suc m) f) (drawn f m K K′ h)

unlabelled : (t b c fuel : Nat) → mapᴼ snd (labelled t b c fuel) ≡ reference t b c fuel
unlabelled t b c fuel = drawn fuel b _ _ λ x g → drawn g c _ _ λ y _ → tested (x + twice y == t) (x , y)
  where
  tested : (d : Bool) (v : Payment) → mapᴼ snd (unnamed (select d v)) ≡ select d v
  tested true  v = refl
  tested false v = refl

------------------------------------------------------------------------
-- The label of a payment, calculated from its two numbers, and read back

turn : Bool → A → A → A
turn true  a b = a
turn false a b = b

way : (m v : Nat) → Label → Label
way zero    v l = l
way (suc m) v l = turn (suc m == v) (false ∷ l) (true ∷ way m v l)

label : (b c : Nat) → Payment → Label
label b c (x , y) = way b x (way c y [])

name : (b c : Nat) → Payment → Labelled Payment
name b c v = label b c v , v

private
  way-here : (m : Nat) (l : Label) → way (suc m) (suc m) l ≡ false ∷ l
  way-here m l = cong (λ d → turn d (false ∷ l) (true ∷ way m (suc m) l)) (==-same (suc m) (suc m) refl)

  way-below : (m v : Nat) (l : Label) → v ≤ m → way (suc m) v l ≡ true ∷ way m v l
  way-below m v l p = cong (λ d → turn d (false ∷ l) (true ∷ way m v l)) (==-other (suc m) v λ e → not-above m (subst (_≤ m) (sym e) p))

  or-top : (m v : Nat) → v ≤ suc m → (suc m ≡ v) ⊎ (v ≤ m)
  or-top m v p with or-less v m
  ... | inl q = inr q
  ... | inr q = inl (≤-antisym (suc m) v q p)
    where open import CA11E.Price using (≤-antisym)

read : Nat → Label → Nat × Label
read zero    l           = 0 , l
read (suc m) []          = 0 , []
read (suc m) (false ∷ l) = suc m , l
read (suc m) (true ∷ l)  = read m l

read-way : (m v : Nat) (l : Label) → v ≤ m → read m (way m v l) ≡ (v , l)
read-way zero    zero l p = refl
read-way (suc m) v    l p with or-top m v p
... | inl refl = cong (read (suc m)) (way-here m l)
... | inr q    = trans (cong (read (suc m)) (way-below m v l q)) (read-way m v l q)

payment-of : (b c : Nat) → Label → Payment
payment-of b c l = let x , l′ = read b l in x , fst (read c l′)

-- A label says which payment it belongs to, so different payments have different labels.
label-tells : (b c : Nat) (v : Payment) → fst v ≤ b → snd v ≤ c → payment-of b c (label b c v) ≡ v
label-tells b c (x , y) p q = trans (cong (λ r → fst r , fst (read c (snd r))) (read-way b x (way c y []) p))
  (cong (λ r → x , fst r) (read-way c y [] q))

------------------------------------------------------------------------
-- Its length is what the search spends on it

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

private
  way-long : (m v : Nat) (l : Label) → v ≤ m → long (way m v l) + v ≡ long l + (m + positive v)
  way-long zero    zero l p = refl
  way-long (suc m) v    l p with or-top m v p
  ... | inl refl = trans (cong (λ l′ → long l′ + suc m) (way-here m l))
                     (trans (sym (+-suc (long l) (suc m))) (cong (λ n → long l + suc n) (trans (cong suc (sym (+-zero m))) (sym (+-suc m 0)))))
  ... | inr q    = trans (cong (λ l′ → long l′ + v) (way-below m v l q)) (trans (cong suc (way-long m v l q)) (sym (+-suc (long l) (m + positive v))))

spent : (t b c : Nat) (v : Payment) → Solution t b c v → long (label b c v) + t ≡ charge b c v
spent t b c (x , y) (p , q , e) = trans (cong (n +_) (sym e)) (trans (sym (+-assoc n x (twice y)))
  (trans (cong (_+ twice y) (way-long b x (way c y []) p))
  (trans (cong (λ k → k + twice y) (+-comm m (b + positive x)))
  (trans (+-assoc (b + positive x) m (twice y))
  (trans (cong ((b + positive x) +_) (trans (sym (+-assoc m y y)) (cong (_+ y) (way-long c y [] q))))
  (trans (+-assoc b (positive x) ((c + positive y) + y))
  (cong (b +_) (trans (cong (positive x +_) (+-assoc c (positive y) y))
  (trans (+-swap (positive x) c (positive y + y))
  (cong (c +_) (trans (cong (positive x +_) (+-comm (positive y) y)) (+-swap (positive x) y (positive y))))))))))))) 
  where
  m = long (way c y [])
  n = long (label b c (x , y))

------------------------------------------------------------------------
-- Each answer of the labelled reference has the label of its payment

private
  Each : (A → Set) → List A → Set
  Each P []       = ⊤
  Each P (x ∷ xs) = P x × Each P xs

  each-++ : {P : A → Set} (xs ys : List A) → Each P xs → Each P ys → Each P (xs ++ ys)
  each-++ []       ys p        q = q
  each-++ (x ∷ xs) ys (h , p) q = h , each-++ xs ys p q

  each-map : {P : B → Set} {Q : A → Set} (f : A → B) → ((a : A) → Q a → P (f a)) → (xs : List A) → Each Q xs → Each P (map f xs)
  each-map f h []       p       = tt
  each-map f h (x ∷ xs) (q , p) = h x q , each-map f h xs p

  -- `N x l`: what K has to show for the label l that follows the draw of x.
  drawn-each : (f m : Nat) (K : Nat → Nat → Outcome (Labelled A)) (P : Labelled A → Set) (Q : Nat → Labelled A → Set)
             → ((x g : Nat) → x ≤ m → Each (Q x) (answers (K x g)))
             → ((x : Nat) (l : Label) (a : A) → x ≤ m → Q x (l , a) → P (way m x l , a)) → Each P (answers (draw f m K))
  drawn-each f       zero    K P Q k h = in-map (answers (K zero f)) (k zero f tt)
    where
    in-map : (xs : List _) → Each (Q zero) xs → Each P xs
    in-map []             q       = tt
    in-map ((l , a) ∷ xs) (q , r) = h zero l a tt q , in-map xs r
  drawn-each zero    (suc m) K P Q k h = tt
  drawn-each (suc f) (suc m) K P Q k h = each-++ (map (extend false) (answers (K (suc m) f))) (map (extend true) (answers (draw f m K)))
    (each-map (extend false) (λ { (l , a) q → subst (λ l′ → P (l′ , a)) (way-here m l) (h (suc m) l a (≤-refl m) q) })
      (answers (K (suc m) f)) (k (suc m) f (≤-refl m)))
    (each-map (extend true) (λ _ q → q) (answers (draw f m K))
      (drawn-each f m K (λ e → P (extend true e)) Q (λ x g p → k x g (≤-suc x m p))
        λ x l a p q → subst (λ l′ → P (l′ , a)) (way-below m x l p) (h x l a (≤-suc x m p) q)))

  Named : (b c : Nat) → Labelled Payment → Set
  Named b c (l , v) = l ≡ label b c v

  all-named : (t b c fuel : Nat) → Each (Named b c) (answers (labelled t b c fuel))
  all-named t b c fuel = drawn-each fuel b _ (Named b c) (λ { x (l , (x′ , y)) → (x′ ≡ x) × (l ≡ way c y []) })
    (λ x g _ → drawn-each g c _ _ (λ { y (l , (x′ , y′)) → (x′ ≡ x) × (y′ ≡ y) × (l ≡ []) })
      (λ y _ _ → tested (x + twice y == t) x y)
      λ { y l (x′ , y′) _ (e , refl , refl) → e , refl })
    λ { x l (x′ , y) _ (refl , refl) → refl }
    where
    tested : (d : Bool) (x y : Nat) → Each (λ { (l , (x′ , y′)) → (x′ ≡ x) × (y′ ≡ y) × (l ≡ []) }) (answers (unnamed (select d (x , y))))
    tested true  x y = (refl , refl , refl) , tt
    tested false x y = tt

  renamed : (b c : Nat) (xs : List (Labelled Payment)) → Each (Named b c) xs → xs ≡ map (name b c) (map snd xs)
  renamed b c []             _        = refl
  renamed b c ((l , v) ∷ xs) (e , p) = two (cong (_, v) e) (renamed b c xs p)
    where
    two : {A : Set} {a a′ : A} {as as′ : List A} → a ≡ a′ → as ≡ as′ → a ∷ as ≡ a′ ∷ as′
    two refl refl = refl

-- So the labelled answers are the filtered interval, each payment with its label.
labelled-answers : (t b c fuel : Nat) → answers (labelled t b c fuel) ≡ map (name b c) (filter (affordable t b c fuel) (interval t b c))
labelled-answers t b c fuel = trans (renamed b c (answers (labelled t b c fuel)) (all-named t b c fuel))
  (cong (map (name b c)) (trans (cong answers (unlabelled t b c fuel)) (reference-answers t b c fuel)))
