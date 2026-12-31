{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36N, the theorems. Both ways to keep the places that were met say the same (1). The pass over the references says `in-form` just when
-- the places and references have CA35T's `Canonical`, and names a reference to no place just when CA34T's reader does (2). So for every text and every
-- request the reader is CA35T's strict reader: the same replies, the same refusals, and the same one of them if there are more (3).
module CA36N.Right where

open import Agda.Builtin.Nat using (_==_ ; _<_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; sameID ; _≤_ ; ≤-refl ; ≤-suc)
open import CA10C.Polynomials using (+-suc ; +-zero)
open import CA10E.Budgets using (≤-trans)
open import CA10D.Agreement using (newest)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (Trie ; leaf ; put) renaming (at to looked-up)
open import CA13D.Arithmetic using (choose)
open import CA14C.Program using (map)
open import CA15E.Assignments using (same-key ; key-itself)
open import CA22B.Text using (Symbol ; same ; same-text ; same-itself)
open import CA32I.Saved using (Code ; Here ; same-plan)
import CA33I.Together as Several
open Several using (Bundle ; bundle ; header ; Spot ; stands)
open import CA34N.Restore using (same-run)
open import CA34T.Once
open import CA34T.Right using (Different)
open import CA35N.Right using (count)
open import CA35T.Canonical using (spot-key ; same-spot ; normalised ; canonical ; Fault ; refused ; other-form ; strictly ; only-if)
open import CA35T.Right using (spot-only ; only ; self ; In-order ; Canonical ; stays ; stays-only ; all-lead ; behind-all ; within ; mapped ; resolved-map)
open import CA36N.OnePass

private
  differ : {X : Set} → true ≡ false → X
  differ ()

  only-just : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  only-just {x = x} e = cong (λ { nothing → x ; (just z) → z }) e

------------------------------------------------------------------------
-- 1. THE PLACES THAT WERE MET

-- `D` are the places that were met, the latest first.
Holds : (how : How) → Met how → List Spot → Set
Holds indexed T D = ((z : Spot) → z ∈ D → looked-up T (spot-key z) ≡ just tt) × ((z : Spot) → looked-up T (spot-key z) ≡ just tt → z ∈ D)
Holds scanned E D = E ≡ D

Entered : (how : How) → Spot → List Spot → Maybe (Met how) → Set
Entered how z D nothing   = z ∈ D
Entered how z D (just T) = (z ∈ D → ⊥) × Holds how T (z ∷ D)

none-holds : (how : How) → Holds how (none-met how) []
none-holds indexed = (λ _ ()) , (λ _ ())
none-holds scanned = refl

private
  among-in : (z : Spot) (D : List Spot) → among z D ≡ true → z ∈ D
  among-in z []       ()
  among-in z (d ∷ D) = by (same-spot z d) refl
    where
    by : (b : Bool) → same-spot z d ≡ b → choose b true (among z D) ≡ true → z ∈ (d ∷ D)
    by true  s _ = inl (sym (only z d s))
    by false _ e = inr (among-in z D e)

  in-among : (z : Spot) (D : List Spot) → z ∈ D → among z D ≡ true
  in-among z (d ∷ D) (inl refl) = cong (λ b → choose b true (among z D)) (self z)
  in-among z (d ∷ D) (inr m)    = by (same-spot z d)
    where
    by : (b : Bool) → choose b true (among z D) ≡ true
    by true  = refl
    by false = in-among z D m

enter-right : (how : How) (z : Spot) (T : Met how) (D : List Spot) → Holds how T D → Entered how z D (enter how z T)
enter-right scanned z E D refl = by (among z E) refl
  where
  by : (b : Bool) → among z E ≡ b → Entered scanned z E (choose b nothing (just (z ∷ E)))
  by true  e = among-in z E e
  by false e = (λ m → differ (trans (sym (in-among z E m)) e)) , refl
enter-right indexed z T D (into , out) = by (looked-up T k) refl
  where
  k = spot-key z
  by : (m : Maybe ⊤) → looked-up T k ≡ m → Entered indexed z D (entered-at m k T)
  by (just tt) e = out z e
  by nothing   e = (λ m → none (trans (sym e) (into z m))) , into′ , out′
    where
    none : nothing ≡ just tt → ⊥
    none ()
    then : (y : Spot) (b : Bool) → sameID (spot-key y) k ≡ b → looked-up (put k tt T) (spot-key y) ≡ newest b tt (looked-up T (spot-key y))
    then y b s = trans (at-put k tt T (spot-key y)) (cong (λ b → newest b tt (looked-up T (spot-key y))) s)
    into′ : (y : Spot) → y ∈ (z ∷ D) → looked-up (put k tt T) (spot-key y) ≡ just tt
    into′ y (inl refl) = then y true (key-itself (spot-key y))
    into′ y (inr m)    = or (sameID (spot-key y) k) refl
      where
      or : (b : Bool) → sameID (spot-key y) k ≡ b → looked-up (put k tt T) (spot-key y) ≡ just tt
      or true  s = then y true s
      or false s = trans (then y false s) (into y m)
    out′ : (y : Spot) → looked-up (put k tt T) (spot-key y) ≡ just tt → y ∈ (z ∷ D)
    out′ y f = or (sameID (spot-key y) k) refl
      where
      or : (b : Bool) → sameID (spot-key y) k ≡ b → y ∈ (z ∷ D)
      or true  s = inl (sym (spot-only y z (same-key (spot-key y) k s)))
      or false s = inr (out y (trans (sym (then y false s)) f))

------------------------------------------------------------------------
-- 2. THE PASS

-- None of these was met, and they are all different.
New : List Spot → List Spot → Set
New D []       = ⊤
New D (z ∷ zs) = (z ∈ D → ⊥) × New (z ∷ D) zs

new-different : (D zs : List Spot) → New D zs → Different same-spot zs × ((z : Spot) → z ∈ zs → z ∈ D → ⊥)
new-different D []       _       = tt , (λ _ ())
new-different D (z ∷ zs) (n , h) = ((λ m → snd R z m (inl refl)) , fst R) , λ { y (inl refl) → n ; y (inr m) k → snd R y m (inr k) }
  where
  R = new-different (z ∷ D) zs h

different-new : (D zs : List Spot) → Different same-spot zs → ((z : Spot) → z ∈ zs → z ∈ D → ⊥) → New D zs
different-new D []       _       _ = tt
different-new D (z ∷ zs) (n , d) h = h z (inl refl) , different-new (z ∷ D) zs d λ { y m (inl refl) → n m ; y m (inr k) → h y (inr m) k }

private
  less : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  less a       zero    ()
  less zero    (suc b) _ = tt
  less (suc a) (suc b) e = less a b e

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    _ = tt
  not-less zero    (suc b) ()
  not-less (suc a) (suc b) e = not-less a b e

  equal : (a b : Nat) → (a == b) ≡ true → a ≡ b
  equal zero    zero    _ = refl
  equal zero    (suc b) ()
  equal (suc a) zero    ()
  equal (suc a) (suc b) e = cong suc (equal a b e)

  itself : (a : Nat) → (a == a) ≡ true
  itself zero    = refl
  itself (suc a) = itself a

  irreflexive : (a b : Nat) → suc a ≤ b → b ≤ a → ⊥
  irreflexive zero    zero    ()
  irreflexive zero    (suc b) _ ()
  irreflexive (suc a) zero    ()
  irreflexive (suc a) (suc b) p q = irreflexive a b p q

  grown : (a b : Nat) → b ≤ (a + b)
  grown zero    b = ≤-refl b
  grown (suc a) b = ≤-suc b (a + b) (grown a b)

-- What each answer says of the references from here on: `all` are the places of the text, `n` of them were met, `zs` are the others.
module _ (all : List Spot) where
  private
    m = count all

  Leads : List Reference → Set
  Leads is = Σ (List (Maybe Spot)) λ ys → resolved all is ≡ inr ys

  Fine : Nat → List Spot → List Spot → List Reference → Set
  Fine n D zs is = New D zs × In-order n is m

  Says : (fine : Set) → List Reference → Form → Set
  Says fine is in-form     = fine × Leads is
  Says fine is another     = (fine → ⊥) × Leads is
  Says fine is (nowhere i) = resolved all is ≡ inl (dangling i)

  private
    one-more : (i : Nat) (is : List Reference) → suc i ≤ m → Leads is → Leads (just i ∷ is)
    one-more i is l (ys , e) = (just (fst x) ∷ ys) , trans (cong (λ a → followed i a (resolved all is)) (snd x)) (cong (joined (just (fst x))) e)
      where
      x = within all i l

    refused-too : (i j : Nat) (is : List Reference) → suc i ≤ m → resolved all is ≡ inl (dangling j) → resolved all (just i ∷ is) ≡ inl (dangling j)
    refused-too i j is l e = trans (cong (λ a → followed i a (resolved all is)) (snd x)) (cong (joined (just (fst x))) e)
      where
      x = within all i l

    -- The same with a reference in front that has its place
    step : (fine fine′ : Set) (r : Reference) (is : List Reference) (a : Form) → (fine → fine′) → (fine′ → fine) → (Leads is → Leads (r ∷ is)) →
           ((j : Nat) → resolved all is ≡ inl (dangling j) → resolved all (r ∷ is) ≡ inl (dangling j)) → Says fine is a → Says fine′ (r ∷ is) a
    step _ _ r is in-form     to from l _ (f , h) = to f , l h
    step _ _ r is another     to from l _ (n , h) = (λ f → n (from f)) , l h
    step _ _ r is (nowhere j) to from _ e h       = e j h

    miss-leads : (is : List Reference) → Leads is → Leads (nothing ∷ is)
    miss-leads is (ys , e) = (nothing ∷ ys) , cong (joined nothing) e

    -- There was a fault already.
    bounds-right : (fine : Set) (is : List Reference) → (fine → ⊥) → Says fine is (bounds m is)
    bounds-right fine []             no = no , [] , refl
    bounds-right fine (nothing ∷ is) no = step fine fine nothing is (bounds m is) (λ f → f) (λ f → f) (miss-leads is) (λ j e → cong (joined nothing) e) (bounds-right fine is no)
    bounds-right fine (just i ∷ is)  no = by (i < m) refl
      where
      by : (b : Bool) → (i < m) ≡ b → Says fine (just i ∷ is) (choose b (bounds m is) (nowhere i))
      by true  e = step fine fine (just i) is (bounds m is) (λ f → f) (λ f → f) (one-more i is (less i m e)) (λ j → refused-too i j is (less i m e)) (bounds-right fine is no)
      by false e = cong (λ a → followed i a (resolved all is)) (behind-all all i (not-less i m e))

  module _ (how : How) where

    mutual

      walk-right : (n : Nat) (zs : List Spot) (T : Met how) (D : List Spot) (is : List Reference) → count zs + n ≡ m → Holds how T D → Says (Fine n D zs is) is (walk how m n zs T is)
      walk-right n []       T D []             c h = (tt , c) , [] , refl
      walk-right n (z ∷ zs) T D []             c h = (λ { (_ , e) → irreflexive n (suc (count zs + n)) (grown (count zs) n) (subst (suc (count zs + n) ≤_) (trans c (sym e)) (≤-refl (suc (count zs + n)))) }) , [] , refl
      walk-right n zs T D (nothing ∷ is) c h = step _ _ nothing is (walk how m n zs T is) (λ f → f) (λ f → f) (miss-leads is) (λ j e → cong (joined nothing) e) (walk-right n zs T D is c h)
      walk-right n zs T D (just i ∷ is)  c h = by (i < n) refl
        where
        n≤m : n ≤ m
        n≤m = subst (n ≤_) c (grown (count zs) n)
        by : (b : Bool) → (i < n) ≡ b → Says (Fine n D zs (just i ∷ is)) (just i ∷ is) (if-earlier how m n zs T i is b)
        by true  e = step _ _ (just i) is (walk how m n zs T is) (λ f → fst f , inl (l , snd f)) from (one-more i is l′) (λ j → refused-too i j is l′) (walk-right n zs T D is c h)
          where
          l  = less i n e
          l′ = ≤-trans (suc i) n m l n≤m
          from : Fine n D zs (just i ∷ is) → Fine n D zs is
          from (a , inl (_ , o)) = a , o
          from (a , inr (q , _)) = ⊥-elim (irreflexive i n l (subst (_≤ i) q (≤-refl i)))
        by false e = or zs c (i == n) refl
          where
          or : (zs : List Spot) → count zs + n ≡ m → (b : Bool) → (i == n) ≡ b → Says (Fine n D zs (just i ∷ is)) (just i ∷ is) (if-next how m n zs T i is b)
          or zs       c false q = bounds-right (Fine n D zs (just i ∷ is)) (just i ∷ is) no
            where
            no : Fine n D zs (just i ∷ is) → ⊥
            no (_ , inl (l , _)) = irreflexive i n l (not-less i n e)
            no (_ , inr (p , _)) = differ (trans (sym (trans (cong (i ==_) (sym p)) (itself i))) q)
          or []       c true  q = cong (λ a → followed i a (resolved all is)) (behind-all all i (subst (_≤ i) c (not-less i n e)))
          or (z ∷ zs) c true  q = new (enter how z T) (enter-right how z T D h)
            where
            i≡n = equal i n q
            l : suc i ≤ m
            l = subst (λ i → suc i ≤ m) (sym i≡n) (subst (suc n ≤_) c (grown (count zs) n))
            new : (E : Maybe (Met how)) → Entered how z D E → Says (Fine n D (z ∷ zs) (just i ∷ is)) (just i ∷ is) (if-new how m n zs is E)
            new nothing   d       = step _ _ (just i) is (bounds m is) (λ f → f) (λ f → f) (one-more i is l) (λ j → refused-too i j is l) (bounds-right _ is λ { ((d′ , _) , _) → d′ d })
            new (just T′) (d , g) = step _ _ (just i) is (walk how m (suc n) zs T′ is) (λ f → (d , fst f) , inr (i≡n , snd f)) from (one-more i is l) (λ j → refused-too i j is l)
                (walk-right (suc n) zs T′ (z ∷ D) is (trans (+-suc (count zs) n) c) g)
              where
              from : Fine n D (z ∷ zs) (just i ∷ is) → Fine (suc n) (z ∷ D) zs is
              from ((_ , a) , inr (_ , o)) = a , o
              from (_ , inl (l , _))       = ⊥-elim (irreflexive i n l (not-less i n e))

-- `in-form` is CA35T's `Canonical`, and a reference to no place is named as CA34T's reader names it.
form-right : (how : How) (h : Several.Header) (zs : List Spot) (is : List Reference) → Says zs (Canonical (bundle h zs , is)) is (form-of how zs is)
form-right how h zs is = by (form-of how zs is) (walk-right zs how 0 zs (none-met how) [] is (+-zero (count zs)) (none-holds how))
  where
  by : (a : Form) → Says zs (Fine zs 0 [] zs is) is a → Says zs (Canonical (bundle h zs , is)) is a
  by in-form     ((a , o) , l) = (fst (new-different [] zs a) , o) , l
  by another     (n , l) = (λ { (a , o) → n (different-new [] zs a (λ _ _ ()) , o) }) , l
  by (nowhere _) e       = e

private
  no-both : {A X : Set} {a : Refusal} {b : A} → _≡_ {A = Refusal ⊎ A} (inl a) (inr b) → X
  no-both ()

-- One answer only is right. So both ways to keep the places give the same.
says-one : (all : List Spot) (fine : Set) (is : List Reference) (a b : Form) → Says all fine is a → Says all fine is b → a ≡ b
says-one all fine is in-form     in-form     _       _       = refl
says-one all fine is another     another     _       _       = refl
says-one all fine is in-form     another     (f , _) (n , _) = ⊥-elim (n f)
says-one all fine is another     in-form     (n , _) (f , _) = ⊥-elim (n f)
says-one all fine is another     (nowhere j) (_ , _ , e) q   = no-both (trans (sym q) e)
says-one all fine is (nowhere i) another     q (_ , _ , e)   = no-both (trans (sym q) e)
says-one all fine is (nowhere i) (nowhere j) p       q       = cong (λ { (inl (dangling k)) → nowhere k ; _ → nowhere i }) (trans (sym p) q)
says-one all fine is in-form     (nowhere j) (_ , _ , e) q   = no-both (trans (sym q) e)
says-one all fine is (nowhere i) in-form     q (_ , _ , e)   = no-both (trans (sym q) e)

same-form : (how how′ : How) (zs : List Spot) (is : List Reference) → form-of how zs is ≡ form-of how′ zs is
same-form how how′ zs is = says-one zs (New [] zs × In-order 0 is (count zs)) is (form-of how zs is) (form-of how′ zs is) (from how) (from how′)
  where
  from : (how : How) → Says zs (New [] zs × In-order 0 is (count zs)) is (form-of how zs is)
  from how = walk-right zs how 0 zs (none-met how) [] is (+-zero (count zs)) (none-holds how)

------------------------------------------------------------------------
-- 3. THE READER

module _ (how : How) (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  same-as-strict : (text : List Symbol) → strictly-once how c f δ g text ≡ strictly c f δ g text
  same-as-strict text = by (decode text) refl
    where
    by : (s : Maybe Shared) → decode text ≡ s → of-shared how c f δ g s ≡ only-if c f δ g (canonical text) (known c f δ g s)
    by nothing                                    _ = refl
    by (just s@(bundle (header v d h ε) zs , is)) e = fits (v == this-version) (same-plan c d) (same-run f δ h ε)
      where
      form = form-right how (header v d h ε) zs is

      its-reply : (r : Refusal ⊎ List (Maybe Spot)) → resolved zs is ≡ r → resolved (map g (map (stands c f δ) zs)) is ≡ mapped g (mapped (stands c f δ) r)
      its-reply r q = trans (resolved-map g (map (stands c f δ) zs) is) (cong (mapped g) (trans (resolved-map (stands c f δ) zs is) (cong (mapped (stands c f δ)) q)))

      the-form : (a : Form) → Says zs (Canonical s) is a →
                 answered how c f δ g (map (stands c f δ) zs) is a ≡ only-if c f δ g (canonical text) (resolved (map g (map (stands c f δ) zs)) is)
      the-form in-form (C , _) = trans (plain (resolved (map g (map (stands c f δ) zs)) is))
          (cong (λ b → only-if c f δ g b (resolved (map g (map (stands c f δ) zs)) is)) (sym (trans (cong (λ t → same t text) (stays text s e C)) (same-itself text))))
        where
        plain : (r : Refusal ⊎ List (Maybe B)) → as-it-is how c f δ g r ≡ only-if c f δ g true r
        plain (inl _) = refl
        plain (inr _) = refl
      the-form another (no , ys , q) = trans (cong (λ b → only-if c f δ g b (inr _)) (sym not-the-form)) (cong (only-if c f δ g (canonical text)) (sym (its-reply (inr ys) q)))
        where
        not-the-form : canonical text ≡ false
        not-the-form = or (canonical text) refl
          where
          or : (b : Bool) → canonical text ≡ b → canonical text ≡ false
          or true  u = ⊥-elim (no (stays-only text s ys e q (same-text (normalised text) text u)))
          or false u = u
      the-form (nowhere i) q = cong (only-if c f δ g (canonical text)) (sym (its-reply (inl (dangling i)) q))

      fits : (a b r : Bool) → if-fit how c f δ g zs is (Several.compared c f δ a b r zs) ≡ only-if c f δ g (canonical text) (behind c f δ g (Several.compared c f δ a b r zs) is)
      fits false _     _     = refl
      fits true  false _     = refl
      fits true  true  false = refl
      fits true  true  true  = the-form (form-of how zs is) form
