{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, the common part, in any order. What a scan of the wishes finds and what a walk
-- through their map finds is described by the same words: it lies in each part, and is one of
-- them or the whole index; or nothing lies in all of them (`Reads`). Only one answer fits
-- (`only-one`). So both find the same (`same-agreed`).
module CA33S.Shared where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA30K.Charge using (==-self ; ==-reads)
open import CA31L.Kept using (Pairs)
open import CA33K.Groups using (same-path?)
open import CA33L.Bound using (Apart ; all-map ; _inside_ ; common-inside ; inside-again)
open import CA33L.Wishes using (Wish ; wish ; common ; common-below ; with-part ; agreed ; agreed-if)
open import CA33S.Counted
open import CA33S.Wished using (Index ; leaf ; node ; Path ; find ; path ; meet ; or-all ; agreed-in)

private
  clash : {X : Set} → false ≡ true → X
  clash ()

  nowhere : {X : Set} {bs : List Bool} → nothing ≡ just bs → X
  nowhere ()

  just-is : {x y : List Bool} → just x ≡ just y → x ≡ y
  just-is {x} e = cong (λ { nothing → x ; (just y) → y }) e

------------------------------------------------------------------------
-- 1. Which part it is

Parts : Set₁
Parts = List Bool → Set

Reads : Parts → Maybe (List Bool) → Set
Reads C (just ds) = ((bs : List Bool) → C bs → ds inside bs) × (C ds ⊎ (ds ≡ []))
Reads C nothing   = (es : List Bool) → ((bs : List Bool) → C bs → es inside bs) → ⊥

private
  tail-is : {a b : Bool} {as bs : List Bool} → (a ∷ as) ≡ (b ∷ bs) → (a ≡ b) × (as ≡ bs)
  tail-is {a} e = cong first e , cong rest e
    where
    first : List Bool → Bool
    first []      = a
    first (x ∷ _) = x
    rest : List Bool → List Bool
    rest []       = []
    rest (_ ∷ xs) = xs

  -- Each inside the other: the same way
  both-ways : (ds es : List Bool) → ds inside es → es inside ds → ds ≡ es
  both-ways []       []       _       _       = refl
  both-ways []       (e ∷ es) (x , ()) _
  both-ways (d ∷ ds) []       _       (x , ())
  both-ways (d ∷ ds) (e ∷ es) (x , p) (y , r) with tail-is p | tail-is r
  ... | refl , p′ | _ , r′ = cong (d ∷_) (both-ways ds es (x , p′) (y , r′))

  in-whole : (ds : List Bool) → ds inside []
  in-whole ds = ds , refl

only-one : (C : Parts) (r r′ : Maybe (List Bool)) → Reads C r → Reads C r′ → r ≡ r′
only-one C nothing   nothing    _       _         = refl
only-one C nothing   (just es)  h       (g , _)   = ⊥-elim (h es g)
only-one C (just ds) nothing    (h , _) g         = ⊥-elim (g ds h)
only-one C (just ds) (just es)  (h , c) (g , c′) = cong just (both-ways ds es (in-other h c′) (in-other g c))
  where
  in-other : {xs ys : List Bool} → ((bs : List Bool) → C bs → xs inside bs) → C ys ⊎ (ys ≡ []) → xs inside ys
  in-other {xs} {ys} f (inl i)    = f ys i
  in-other {xs} {ys} f (inr refl) = in-whole xs

reads-as : (C D : Parts) → ((bs : List Bool) → C bs → D bs) → ((bs : List Bool) → D bs → C bs) → (r : Maybe (List Bool)) → Reads C r → Reads D r
reads-as C D to from nothing   h       = λ es g → h es (λ bs c → g bs (to bs c))
reads-as C D to from (just ds) (h , c) = (λ bs d → h bs (from bs d)) , by c
  where
  by : C ds ⊎ (ds ≡ []) → D ds ⊎ (ds ≡ [])
  by (inl i) = inl (to ds i)
  by (inr e) = inr e

------------------------------------------------------------------------
-- 2. Two collections

private
  -- The smaller one is one of the two.
  either : (bs cs ds : List Bool) → common bs cs ≡ just ds → (ds ≡ bs) ⊎ (ds ≡ cs)
  either []       cs       ds e = inr (sym (just-is e))
  either (b ∷ bs) []       ds e = inl (sym (just-is e))
  either (b ∷ bs) (c ∷ cs) ds e = by b c (common bs cs) refl e
    where
    longer : (b : Bool) (es : List Bool) → (es ≡ bs) ⊎ (es ≡ cs) → ((b ∷ es) ≡ (b ∷ bs)) ⊎ ((b ∷ es) ≡ (b ∷ cs))
    longer b es (inl i) = inl (cong (b ∷_) i)
    longer b es (inr i) = inr (cong (b ∷_) i)
    by : (b c : Bool) (r : Maybe (List Bool)) → common bs cs ≡ r → common-below b c r ≡ just ds → (ds ≡ (b ∷ bs)) ⊎ (ds ≡ (c ∷ cs))
    by true  true  (just es) h e = subst (λ xs → (xs ≡ (true ∷ bs)) ⊎ (xs ≡ (true ∷ cs))) (just-is e) (longer true es (either bs cs es h))
    by false false (just es) h e = subst (λ xs → (xs ≡ (false ∷ bs)) ⊎ (xs ≡ (false ∷ cs))) (just-is e) (longer false es (either bs cs es h))
    by true  true  nothing   h ()
    by false false nothing   h ()
    by true  false _         h ()
    by false true  _         h ()

  -- If they lie apart, nothing is in both.
  apart-parts : (bs cs es : List Bool) → common bs cs ≡ nothing → es inside bs → es inside cs → ⊥
  apart-parts []       cs       es ()
  apart-parts (b ∷ bs) []       es ()
  apart-parts (b ∷ bs) (c ∷ cs) []       n (x , ()) _
  apart-parts (b ∷ bs) (c ∷ cs) (e ∷ es) n (x , p) (y , r) with tail-is p | tail-is r
  ... | refl , p′ | refl , r′ = apart-parts bs cs es (by e (common bs cs) n) (x , p′) (y , r′)
    where
    by : (b : Bool) (r : Maybe (List Bool)) → common-below b b r ≡ nothing → r ≡ nothing
    by b     nothing  _  = refl
    by true  (just _) ()
    by false (just _) ()

reads-both : (C D : Parts) (r r′ : Maybe (List Bool)) → Reads C r → Reads D r′ → Reads (λ bs → C bs ⊎ D bs) (meet r r′)
reads-both C D nothing   r′        h       g       = λ es f → h es (λ bs c → f bs (inl c))
reads-both C D (just bs) nothing   h       g       = λ es f → g es (λ bs d → f bs (inr d))
reads-both C D (just bs) (just cs) (h , c) (g , d) = by (common bs cs) refl
  where
  -- Each of the two is one of the parts, or the whole index.
  of-two : {ds : List Bool} → (C bs ⊎ (bs ≡ [])) → (D cs ⊎ (cs ≡ [])) → (ds ≡ bs) ⊎ (ds ≡ cs) → (C ds ⊎ D ds) ⊎ (ds ≡ [])
  of-two (inl i) _       (inl refl) = inl (inl i)
  of-two (inr e) _       (inl refl) = inr e
  of-two _       (inl i) (inr refl) = inl (inr i)
  of-two _       (inr e) (inr refl) = inr e
  in-part : {X : Parts} {xs es : List Bool} → X xs ⊎ (xs ≡ []) → ((ys : List Bool) → X ys → es inside ys) → es inside xs
  in-part {xs = xs}   (inl i)    f = f xs i
  in-part {es = es} (inr refl) f = in-whole es
  by : (r : Maybe (List Bool)) → common bs cs ≡ r → Reads (λ bs → C bs ⊎ D bs) r
  by nothing   e = λ es f → apart-parts bs cs es e (in-part {C} c (λ ys i → f ys (inl i))) (in-part {D} d (λ ys i → f ys (inr i)))
  by (just ds) e = (λ { xs (inl i) → inside-again ds bs xs (fst (common-inside bs cs ds e)) (h xs i)
                      ; xs (inr i) → inside-again ds cs xs (snd (common-inside bs cs ds e)) (g xs i) }) , of-two c d (either bs cs ds e)

private
  itself : (bs : List Bool) → bs inside bs
  itself bs = [] , sym (end bs)
    where
    end : (xs : List Bool) → (xs ++ []) ≡ xs
    end []       = refl
    end (x ∷ xs) = cong (x ∷_) (end xs)

  reads-one : (bs : List Bool) → Reads (λ xs → xs ≡ bs) (just bs)
  reads-one bs = (λ { xs refl → itself bs }) , inl refl

  reads-none : Reads (λ xs → ⊥) (just [])
  reads-none = (λ xs ()) , inr refl

------------------------------------------------------------------------
-- 3. The scan

-- The part of some wish about this version
Of-one : Nat → List Wish → Parts
Of-one j []                 bs = ⊥
Of-one j (wish n i cs ∷ ws) bs = (((j == i) ≡ true) × (bs ≡ cs)) ⊎ Of-one j ws bs

scan-reads : (j : Nat) (ws : List Wish) → Reads (Of-one j ws) (agreed j ws)
scan-reads j []                 = reads-none
scan-reads j (wish n i cs ∷ ws) = by (j == i) refl
  where
  D = Of-one j ws
  rest = scan-reads j ws
  by : (b : Bool) → (j == i) ≡ b → Reads (λ bs → (((j == i) ≡ true) × (bs ≡ cs)) ⊎ D bs) (agreed-if b cs (agreed j ws))
  by true  e = reads-as (λ bs → (bs ≡ cs) ⊎ D bs) _ (λ { bs (inl q) → inl (e , q) ; bs (inr d) → inr d }) (λ { bs (inl (_ , q)) → inl q ; bs (inr d) → inr d })
    (with-part cs (agreed j ws)) (subst (Reads (λ bs → (bs ≡ cs) ⊎ D bs)) (as-meet (agreed j ws)) (reads-both (λ bs → bs ≡ cs) D (just cs) (agreed j ws) (reads-one cs) rest))
    where
    as-meet : (r : Maybe (List Bool)) → meet (just cs) r ≡ with-part cs r
    as-meet nothing  = refl
    as-meet (just _) = refl
  by false e = reads-as D _ (λ bs → inr) (λ { bs (inl (t , _)) → clash (trans (sym e) t) ; bs (inr d) → d }) (agreed j ws) rest

-- It stands under the name of its session, and nothing else is there.
one-to-path : (j : Nat) (ws : List Wish) → Pairs Apart ws → (bs : List Bool) → Of-one j ws bs → Σ Path (λ p → part-at j p ws ≡ just bs)
one-to-path j (wish n i cs ∷ ws) (a , as) bs (inl (e , refl)) = path n , trans (cong (λ b → the-part b (same-path? (path n) (path n)) cs (part-at j (path n) ws)) e) (here (same-path? (path n) (path n)))
  where
  here : (d : (path n ≡ path n) ⊎ (path n ≡ path n → ⊥)) → the-part true d cs (part-at j (path n) ws) ≡ just cs
  here (inl _) = refl
  here (inr d) = ⊥-elim (d refl)
one-to-path j (wish n i cs ∷ ws) (a , as) bs (inr h) = among-rest (one-to-path j ws as bs h)
  where
  among-rest : Σ Path (λ p → part-at j p ws ≡ just bs) → Σ Path (λ p → part-at j p (wish n i cs ∷ ws) ≡ just bs)
  among-rest (p , e) = p , by (j == i) (same-path? (path n) p)
    where
    by : (b : Bool) (d : (path n ≡ p) ⊎ (path n ≡ p → ⊥)) → the-part b d cs (part-at j p ws) ≡ just bs
    by false _          = e
    by true  (inr _)    = e
    by true  (inl refl) = nowhere (trans (sym (part-none n j ws a)) e)

path-to-one : (j : Nat) (p : Path) (ws : List Wish) (bs : List Bool) → part-at j p ws ≡ just bs → Of-one j ws bs
path-to-one j p []                 bs ()
path-to-one j p (wish n i cs ∷ ws) bs h = by (j == i) refl (same-path? (path n) p) h
  where
  by : (b : Bool) → (j == i) ≡ b → (d : (path n ≡ p) ⊎ (path n ≡ p → ⊥)) → the-part b d cs (part-at j p ws) ≡ just bs → Of-one j (wish n i cs ∷ ws) bs
  by true  e (inl _) h = inl (e , sym (just-is h))
  by true  e (inr _) h = inr (path-to-one j p ws bs h)
  by false e _       h = inr (path-to-one j p ws bs h)

------------------------------------------------------------------------
-- 4. The walk

In-map : Index (List Bool) → Parts
In-map P bs = Σ Path (λ p → find P p ≡ just bs)

walk-reads : (P : Index (List Bool)) → Reads (In-map P) (agreed-in P)
walk-reads leaf         = reads-as (λ _ → ⊥) (In-map leaf) (λ bs ()) (λ { bs (p , h) → nowhere h }) (just []) reads-none
walk-reads (node l x r) = reads-as Three (In-map (node l x r)) to from (meet (or-all x) (meet (agreed-in l) (agreed-in r)))
  (reads-both (λ bs → x ≡ just bs) (λ bs → In-map l bs ⊎ In-map r bs) (or-all x) (meet (agreed-in l) (agreed-in r)) (own x) (reads-both (In-map l) (In-map r) (agreed-in l) (agreed-in r) (walk-reads l) (walk-reads r)))
  where
  Three : Parts
  Three bs = (x ≡ just bs) ⊎ (In-map l bs ⊎ In-map r bs)
  to : (bs : List Bool) → Three bs → In-map (node l x r) bs
  to bs (inl e)             = [] , e
  to bs (inr (inl (p , e))) = (false ∷ p) , e
  to bs (inr (inr (p , e))) = (true ∷ p) , e
  from : (bs : List Bool) → In-map (node l x r) bs → Three bs
  from bs ([]          , e) = inl e
  from bs ((false ∷ p) , e) = inr (inl (p , e))
  from bs ((true ∷ p)  , e) = inr (inr (p , e))
  own : (x : Maybe (List Bool)) → Reads (λ bs → x ≡ just bs) (or-all x)
  own nothing   = reads-as (λ _ → ⊥) _ (λ bs ()) (λ bs → nowhere) (just []) reads-none
  own (just cs) = reads-as (λ bs → bs ≡ cs) _ (λ bs e → cong just (sym e)) (λ bs e → sym (just-is e)) (just cs) (reads-one cs)

------------------------------------------------------------------------
-- 5. Both find the same.

same-agreed : (j : Nat) (ws : List Wish) (P : Index (List Bool)) → Pairs Apart ws → ((p : Path) → find P p ≡ part-at j p ws) → agreed-in P ≡ agreed j ws
same-agreed j ws P a h = only-one (Of-one j ws) (agreed-in P) (agreed j ws)
  (reads-as (In-map P) (Of-one j ws) (λ { bs (p , e) → path-to-one j p ws bs (trans (sym (h p)) e) }) (λ bs i → by bs (one-to-path j ws a bs i)) (agreed-in P) (walk-reads P)) (scan-reads j ws)
  where
  by : (bs : List Bool) → Σ Path (λ p → part-at j p ws ≡ just bs) → In-map P bs
  by bs (p , e) = p , trans (h p) e
