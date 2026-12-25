{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16C, the theorem: a state that answers the footprint alike has the same
-- whole run, footprint included. So the ordered traces, the fuel they leave and the
-- status can be taken from the old run, and the search can go on from them.
module CA16C.Reuse where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA13I.Keys using (keys; Agree; agree-left; agree-right)
open import CA13I.Replay
open import CA16C.Footprint

private variable
  A B : Set

matches-left : (xs ys : List Need) {ε : Decisions} → Matches (xs ++ ys) ε → Matches xs ε
matches-left []       ys m       = tt
matches-left (x ∷ xs) ys (e , m) = e , matches-left xs ys m

matches-right : (xs ys : List Need) {ε : Decisions} → Matches (xs ++ ys) ε → Matches ys ε
matches-right []       ys m       = m
matches-right (x ∷ xs) ys (e , m) = matches-right xs ys m

matches-++ : (xs ys : List Need) {ε : Decisions} → Matches xs ε → Matches ys ε → Matches (xs ++ ys) ε
matches-++ []       ys m       k = k
matches-++ (x ∷ xs) ys (e , m) k = e , matches-++ xs ys m k

------------------------------------------------------------------------
-- The main result, for any decisions of the run's own

same-walk     : (n : Nat) (Δ : Decisions) (t : Tree A) (δ ε : Decisions) → Matches (footprint (walk n Δ δ t)) ε → walk n Δ ε t ≡ walk n Δ δ t
same-at-home  : (h : Maybe Bool) (n : Nat) (Δ : Decisions) (i : ID) (l r : Tree A) (δ ε : Decisions)
              → Matches (footprint (at-home h n Δ δ i l r)) ε → at-home h n Δ ε i l r ≡ at-home h n Δ δ i l r
same-incoming : (d : Maybe Bool) (n : Nat) (Δ : Decisions) (i : ID) (l r : Tree A) (δ ε : Decisions)
              → Matches (footprint (incoming d n Δ δ i l r)) ε → incoming d n Δ ε i l r ≡ incoming d n Δ δ i l r
same-walk n Δ (ret _)        δ ε m = refl
same-walk n Δ (choice i l r) δ ε m = same-at-home (decided i Δ) n Δ i l r δ ε m
same-walk n Δ fail           δ ε m = refl
same-at-home (just false) n Δ i l r δ ε m       = same-walk n Δ l δ ε m
same-at-home (just true)  n Δ i l r δ ε m       = same-walk n Δ r δ ε m
same-at-home nothing      n Δ i l r δ ε (e , m) = trans
  (cong (λ d → asked (i , d) (incoming d n Δ ε i l r)) e)
  (cong (asked (i , decided i δ)) (same-incoming (decided i δ) n Δ i l r δ ε m))
same-incoming (just false) n       Δ i l r δ ε m = same-walk n Δ l δ ε m
same-incoming (just true)  n       Δ i l r δ ε m = same-walk n Δ r δ ε m
same-incoming nothing      zero    Δ i l r δ ε m = refl
same-incoming nothing      (suc n) Δ i l r δ ε m = both-sides
  (same-walk n _ l δ ε (matches-left (footprint L) (footprint R) m))
  (same-walk n _ r δ ε (matches-right (footprint L) (footprint R) m))
  where
  L = walk n ((i , false) ∷ Δ) δ l
  R = walk n ((i , true) ∷ Δ) δ r
  both-sides : {p p′ q q′ : Run _} → p ≡ p′ → q ≡ q′ → beside p q ≡ beside p′ q′
  both-sides refl refl = refl

-- A run always fits its own state. So `Matches` says exactly that the footprints are equal.
own     : (n : Nat) (Δ δ : Decisions) (t : Tree A) → Matches (footprint (walk n Δ δ t)) δ
own-at  : (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → Matches (footprint (at-home h n Δ δ i l r)) δ
own-in  : (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → Matches (footprint (incoming d n Δ δ i l r)) δ
own n Δ δ (ret _)        = tt
own n Δ δ (choice i l r) = own-at (decided i Δ) n Δ δ i l r
own n Δ δ fail           = tt
own-at (just false) n Δ δ i l r = own n Δ δ l
own-at (just true)  n Δ δ i l r = own n Δ δ r
own-at nothing      n Δ δ i l r = refl , own-in (decided i δ) n Δ δ i l r
own-in (just false) n       Δ δ i l r = own n Δ δ l
own-in (just true)  n       Δ δ i l r = own n Δ δ r
own-in nothing      zero    Δ δ i l r = tt
own-in nothing      (suc n) Δ δ i l r = matches-++ (footprint (walk n ((i , false) ∷ Δ) δ l)) _ (own n _ δ l) (own n _ δ r)

fits→equal : (n : Nat) (t : Tree A) (δ ε : Decisions) → Matches (footprint (recorded n δ t)) ε → recorded n ε t ≡ recorded n δ t
fits→equal n t = same-walk n [] t

equal→fits : (n : Nat) (t : Tree A) (δ ε : Decisions) → footprint (recorded n ε t) ≡ footprint (recorded n δ t) → Matches (footprint (recorded n δ t)) ε
equal→fits n t δ ε e = subst (λ xs → Matches xs ε) e (own n [] ε t)

------------------------------------------------------------------------
-- The recorder is the search: its traces are those of CA13I

private
  orElse : Maybe Bool → Maybe Bool → Maybe Bool
  orElse nothing  e = e
  orElse (just b) e = just b

  decided-++ : (i : ID) (Δ δ : Decisions) → decided i (Δ ++ δ) ≡ orElse (decided i Δ) (decided i δ)
  decided-++ i []            δ = refl
  decided-++ i ((j , b) ∷ Δ) δ with sameID i j
  ... | true  = refl
  ... | false = decided-++ i Δ δ

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  each-++ : (f : A → B) (xs ys : List A) → each-of f (xs ++ ys) ≡ each-of f xs ++ each-of f ys
  each-++ f []       ys = refl
  each-++ f (x ∷ xs) ys = cong (f x ∷_) (each-++ f xs ys)

  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

  with-answers : {xs ys : List A} {s : Status} → xs ≡ ys → outcome xs s ≡ outcome ys s
  with-answers refl = refl

-- The run's own decisions stand in front, so a trace holds all of them.
after : Decisions → Trace A → Trace A
after Δ (trace v Λ g) = trace v (Λ ++ Δ) g

private
  after-noted : (i : ID) (b : Bool) (Δ : Decisions) (xs : List (Trace A)) → each-of (after Δ) (each-of (noted i b) xs) ≡ each-of (after ((i , b) ∷ Δ)) xs
  after-noted i b Δ []                 = refl
  after-noted i b Δ (trace v Λ g ∷ xs) = cons (cong (λ Λ → trace v Λ g) (++-assoc Λ ((i , b) ∷ []) Δ)) (after-noted i b Δ xs)
    where
    cons : {x y : Trace _} {xs ys : List (Trace _)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    cons refl refl = refl

walk-traces   : (n : Nat) (Δ δ : Decisions) (t : Tree A) → traces (walk n Δ δ t) ≡ on-answers (after Δ) (traced n (Δ ++ δ) t)
home-traces   : (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A)
              → traces (at-home h n Δ δ i l r) ≡ on-answers (after Δ) (tracedC (orElse h (decided i δ)) n (Δ ++ δ) i l r)
in-traces     : (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A)
              → traces (incoming d n Δ δ i l r) ≡ on-answers (after Δ) (tracedC d n (Δ ++ δ) i l r)
walk-traces n Δ δ (ret _)        = refl
walk-traces n Δ δ (choice i l r) = trans (home-traces (decided i Δ) n Δ δ i l r)
  (cong (λ d → on-answers (after Δ) (tracedC d n (Δ ++ δ) i l r)) (sym (decided-++ i Δ δ)))
walk-traces n Δ δ fail           = refl
home-traces (just false) n Δ δ i l r = walk-traces n Δ δ l
home-traces (just true)  n Δ δ i l r = walk-traces n Δ δ r
home-traces nothing      n Δ δ i l r = in-traces (decided i δ) n Δ δ i l r
in-traces (just false) n       Δ δ i l r = walk-traces n Δ δ l
in-traces (just true)  n       Δ δ i l r = walk-traces n Δ δ r
in-traces nothing      zero    Δ δ i l r = refl
in-traces {A} nothing  (suc n) Δ δ i l r = trans
  (joined (side false l) (side true r))
  (with-answers (sym (each-++ (after Δ) (each-of (noted i false) (answers (traced n _ l))) (each-of (noted i true) (answers (traced n _ r))))))
  where
  side : (b : Bool) (u : Tree A) → traces (walk n ((i , b) ∷ Δ) δ u) ≡ on-answers (after Δ) (on-answers (noted i b) (traced n ((i , b) ∷ Δ ++ δ) u))
  side b u = trans (walk-traces n ((i , b) ∷ Δ) δ u) (with-answers (sym (after-noted i b Δ (answers (traced n _ u)))))

recorded-traces : (n : Nat) (δ : Decisions) (t : Tree A) → traces (recorded n δ t) ≡ traced n δ t
recorded-traces n δ t = trans (walk-traces n [] δ t) (with-answers (unchanged (answers (traced n δ t))))
  where
  unchanged : (xs : List (Trace _)) → each-of (after []) xs ≡ xs
  unchanged []                 = refl
  unchanged (trace v Λ g ∷ xs) = cons (cong (λ Λ → trace v Λ g) (++-[] Λ)) (unchanged xs)
    where
    cons : {x y : Trace _} {xs ys : List (Trace _)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    cons refl refl = refl

-- The search of Kics.Runtime keeps the values and the status.
values  : (n : Nat) (δ : Decisions) (t : Tree A) → search n δ t ≡ on-answers value (traced n δ t)
valuesC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → searchC d n δ i l r ≡ on-answers value (tracedC d n δ i l r)
values n δ (ret _)        = refl
values n δ (choice i l r) = valuesC (decided i δ) n δ i l r
values n δ fail           = refl
valuesC (just false) n       δ i l r = values n δ l
valuesC (just true)  n       δ i l r = values n δ r
valuesC nothing      zero    δ i l r = refl
valuesC {A} nothing  (suc n) δ i l r = trans (joined (side false l) (side true r))
  (with-answers (sym (each-++ value (each-of (noted i false) (answers (traced n _ l))) (each-of (noted i true) (answers (traced n _ r))))))
  where
  same : (b : Bool) (xs : List (Trace A)) → each-of value xs ≡ each-of value (each-of (noted i b) xs)
  same b []                 = refl
  same b (trace v _ _ ∷ xs) = cong (v ∷_) (same b xs)
  side : (b : Bool) (u : Tree A) → search n ((i , b) ∷ δ) u ≡ on-answers value (on-answers (noted i b) (traced n ((i , b) ∷ δ) u))
  side b u = trans (values n _ u) (with-answers (same b (answers (traced n _ u))))

------------------------------------------------------------------------
-- What may be taken from an old run

module _ (n : Nat) (t : Tree A) (δ ε : Decisions) (fits : Matches (footprint (recorded n δ t)) ε) where

  reuse-traces : traced n ε t ≡ traces (recorded n δ t)
  reuse-traces = trans (sym (recorded-traces n ε t)) (cong traces (fits→equal n t δ ε fits))

  reuse-search : search n ε t ≡ on-answers value (traces (recorded n δ t))
  reuse-search = trans (values n ε t) (cong (on-answers value) reuse-traces)

  -- The continuation may ask for any key. It is answered by the new state.
  reuse-then : (k : A → Tree B) → search n ε (t >>=ᵀ k) ≡ replay ε k (traces (recorded n δ t))
  reuse-then k = trans (replayed n t k ε) (cong (replay ε k) reuse-traces)

------------------------------------------------------------------------
-- The test and the shorter list are sound

private
  and-both : (p q : Bool) → (p && q) ≡ true → (p ≡ true) × (q ≡ true)
  and-both true q e = refl , e
  and-both false q ()

  same→equal : (d e : Maybe Bool) → same-answer d e ≡ true → d ≡ e
  same→equal nothing      nothing      e = refl
  same→equal nothing      (just _)     ()
  same→equal (just _)     nothing      ()
  same→equal (just false) (just false) e = refl
  same→equal (just false) (just true)  ()
  same→equal (just true)  (just false) ()
  same→equal (just true)  (just true)  e = refl

  equal→same : (d : Maybe Bool) → same-answer d d ≡ true
  equal→same nothing      = refl
  equal→same (just false) = refl
  equal→same (just true)  = refl

  same-key : (i j : ID) → sameID i j ≡ true → i ≡ j
  same-key []          []          e = refl
  same-key []          (_ ∷ j)     ()
  same-key (false ∷ i) []          ()
  same-key (true ∷ i)  []          ()
  same-key (false ∷ i) (false ∷ j) e = cong (false ∷_) (same-key i j e)
  same-key (false ∷ i) (true ∷ j)  ()
  same-key (true ∷ i)  (false ∷ j) ()
  same-key (true ∷ i)  (true ∷ j)  e = cong (true ∷_) (same-key i j e)

test-sound : (xs : List Need) (ε : Decisions) → matches xs ε ≡ true → Matches xs ε
test-sound []             ε e = tt
test-sound ((i , d) ∷ xs) ε e = let p , q = and-both (same-answer (decided i ε) d) _ e in same→equal (decided i ε) d p , test-sound xs ε q

test-complete : (xs : List Need) (ε : Decisions) → Matches xs ε → matches xs ε ≡ true
test-complete []             ε m          = refl
test-complete ((i , d) ∷ xs) ε (refl , m) = trans (cong (_&& matches xs ε) (equal→same (decided i ε))) (test-complete xs ε m)

private
  in-list : (x : Need) (xs : List Need) {ε : Decisions} → listed x xs ≡ true → Matches xs ε → Matches (x ∷ []) ε
  in-list (i , d) ((j , e) ∷ xs) {ε} h (m , ms) = go (sameID i j && same-answer d e) refl h
    where
    go : (b : Bool) → (sameID i j && same-answer d e) ≡ b → (b || listed (i , d) xs) ≡ true → Matches ((i , d) ∷ []) ε
    go true  s h = let p , q = and-both (sameID i j) _ s in
      trans (cong (λ k → decided k ε) (same-key i j p)) (trans m (sym (same→equal d e q))) , tt
    go false s h = in-list (i , d) xs h ms

once-sound : (xs : List Need) {ε : Decisions} → Matches (once xs) ε → Matches xs ε
once-sound []       m = tt
once-sound (x ∷ xs) {ε} m = go (listed x (once xs)) refl m
  where
  go : (b : Bool) → listed x (once xs) ≡ b → Matches (addB b x (once xs)) ε → Matches (x ∷ xs) ε
  go true  l m       = fst (in-list x (once xs) l m) , once-sound xs m
  go false l (e , m) = e , once-sound xs m

once-complete : (xs : List Need) {ε : Decisions} → Matches xs ε → Matches (once xs) ε
once-complete []       m       = tt
once-complete (x ∷ xs) {ε} (e , m) = go (listed x (once xs))
  where
  go : (b : Bool) → Matches (addB b x (once xs)) ε
  go true  = once-complete xs m
  go false = e , once-complete xs m

------------------------------------------------------------------------
-- Compared with the keys that the tree has

names : List Need → List ID
names []             = []
names ((i , _) ∷ xs) = i ∷ names xs

-- Every key of the footprint is one of the tree's.
Within : List ID → List ID → Set
Within xs ks = {i : ID} → i ∈ xs → i ∈ ks

names-++ : (xs ys : List Need) → names (xs ++ ys) ≡ names xs ++ names ys
names-++ []             ys = refl
names-++ ((i , _) ∷ xs) ys = cong (i ∷_) (names-++ xs ys)

within-keys : (n : Nat) (Δ δ : Decisions) (t : Tree A) → Within (names (footprint (walk n Δ δ t))) (keys t)
within-home : (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → Within (names (footprint (at-home h n Δ δ i l r))) (i ∷ keys l ++ keys r)
within-in   : (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → Within (names (footprint (incoming d n Δ δ i l r))) (keys l ++ keys r)
within-keys n Δ δ (ret _)        ()
within-keys n Δ δ (choice i l r) x = within-home (decided i Δ) n Δ δ i l r x
within-keys n Δ δ fail           ()
within-home (just false) n Δ δ i l r x       = inr (∈-++ˡ (keys l) (within-keys n Δ δ l x))
within-home (just true)  n Δ δ i l r x       = inr (∈-++ʳ (keys l) (within-keys n Δ δ r x))
within-home nothing      n Δ δ i l r (inl e) = inl e
within-home nothing      n Δ δ i l r (inr x) = inr (within-in (decided i δ) n Δ δ i l r x)
within-in (just false) n       Δ δ i l r x = ∈-++ˡ (keys l) (within-keys n Δ δ l x)
within-in (just true)  n       Δ δ i l r x = ∈-++ʳ (keys l) (within-keys n Δ δ r x)
within-in nothing      zero    Δ δ i l r ()
within-in nothing      (suc n) Δ δ i l r {j} x with ∈-++⁻ (names (footprint (walk n ((i , false) ∷ Δ) δ l))) (subst (j ∈_) (names-++ (footprint (walk n ((i , false) ∷ Δ) δ l)) _) x)
... | inl y = ∈-++ˡ (keys l) (within-keys n _ δ l y)
... | inr y = ∈-++ʳ (keys l) (within-keys n _ δ r y)

-- So CA13I's test accepts no state that this one refuses.
agree→at : (ks : List ID) {δ ε : Decisions} {i : ID} → Agree ks δ ε → i ∈ ks → decided i δ ≡ decided i ε
agree→at (k ∷ ks) (e , a) (inl refl) = e
agree→at (k ∷ ks) (e , a) (inr x)    = agree→at ks a x

private
  match-all : (xs : List Need) (δ ε : Decisions) → Matches xs δ → ({i : ID} → i ∈ names xs → decided i δ ≡ decided i ε) → Matches xs ε
  match-all []             δ ε m       h = tt
  match-all ((i , d) ∷ xs) δ ε (e , m) h = trans (sym (h (inl refl))) e , match-all xs δ ε m (λ x → h (inr x))

agree→matches : (n : Nat) (t : Tree A) (δ ε : Decisions) → Agree (keys t) δ ε → Matches (footprint (recorded n δ t)) ε
agree→matches n t δ ε a = match-all (footprint (recorded n δ t)) δ ε (own n [] δ t) λ x → agree→at (keys t) a (within-keys n [] δ t x)
