{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, theorems about members in parts, for every ledger. Two lists are mixed into one, and each member of one is apart from each of the
-- other. Then the regions of the whole are the regions of both, mixed. So their number and their limits add up.

module CA36S.Mixed where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose ; +-assoc ; +-comm)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest)
open import CA32D.Many using (Choice)
open import CA34H.Cliques using (apart)
open import CA36D.Regions
open import CA36S.Kept

private variable
  A : Set
  n : Nat

cong₂ : {A B C : Set} (f : A → B → C) {a b : A} {c d : B} → a ≡ b → c ≡ d → f a c ≡ f b d
cong₂ f refl refl = refl

both-yes : (p q : Bool) → choose p q false ≡ true → (p ≡ true) × (q ≡ true)
both-yes true  q e = refl , e
both-yes false q ()

------------------------------------------------------------------------
-- 1. Two lists in one

data Mix {A : Set} : List A → List A → List A → Set where
  none  : Mix [] [] []
  left  : {x : A} {xs ys zs : List A} → Mix xs ys zs → Mix (x ∷ xs) ys (x ∷ zs)
  right : {y : A} {xs ys zs : List A} → Mix xs ys zs → Mix xs (y ∷ ys) (y ∷ zs)

-- The same for members, with what the ledger says of the two sides
data Mixed (t : Ledger n) : List (Var n) → List (Var n) → List (Var n) → Set where
  none  : Mixed t [] [] []
  left  : {i : Var n} {xs ys zs : List (Var n)} → from-all t i ys ≡ true → Mixed t xs ys zs → Mixed t (i ∷ xs) ys (i ∷ zs)
  right : {i : Var n} {xs ys zs : List (Var n)} → from-all t i xs ≡ true → Mixed t xs ys zs → Mixed t xs (i ∷ ys) (i ∷ zs)

module _ (t : Ledger n) where

  alone : (ms : List (Var n)) → Mixed t ms [] ms
  alone []       = none
  alone (m ∷ ms) = left refl (alone ms)

  from-both : (i : Var n) (g h : List (Var n)) → from-all t i g ≡ true → from-all t i h ≡ true → from-all t i (g ++ h) ≡ true
  from-both i []       h p q = q
  from-both i (m ∷ ms) h p q = let a , b = both-yes _ _ p in trans (cong (λ d → choose d (from-all t i (ms ++ h)) false) a) (from-both i ms h b q)

  -- Apart from a whole is apart from its two sides.
  from-sides : (i : Var n) {xs ys zs : List (Var n)} → Mixed t xs ys zs → from-all t i zs ≡ true → (from-all t i xs ≡ true) × (from-all t i ys ≡ true)
  from-sides i none        e = refl , refl
  from-sides i (left {x} _ m)  e = let a , b = both-yes _ _ e ; p , q = from-sides i m b in trans (cong (λ d → choose d _ false) a) p , q
  from-sides i (right {y} _ m) e = let a , b = both-yes _ _ e ; p , q = from-sides i m b in p , trans (cong (λ d → choose d _ false) a) q

  from-whole : (i : Var n) {xs ys zs : List (Var n)} → Mixed t xs ys zs → from-all t i xs ≡ true → from-all t i ys ≡ true → from-all t i zs ≡ true
  from-whole i none        p q = refl
  from-whole i (left _ m)  p q = let a , b = both-yes _ _ p in trans (cong (λ d → choose d _ false) a) (from-whole i m b q)
  from-whole i (right _ m) p q = let a , b = both-yes _ _ q in trans (cong (λ d → choose d _ false) a) (from-whole i m p b)

  -- What a mix of a given list looks like. Agda doesn't match a proof whose list is known already, so it is opened here first.
  Nil : {A : Set} → List A → Set
  Nil []      = ⊤
  Nil (_ ∷ _) = ⊥

  Begins : {A : Set} → A → List A → (List A → Set) → Set
  Begins z []       P = ⊥
  Begins z (x ∷ xs) P = (x ≡ z) × P xs

  Opened : List (Var n) → List (Var n) → List (Var n) → Set
  Opened xs ys []       = Nil xs × Nil ys
  Opened xs ys (z ∷ zs) = Begins z xs (λ xs → (from-all t z ys ≡ true) × Mixed t xs ys zs) ⊎ Begins z ys (λ ys → (from-all t z xs ≡ true) × Mixed t xs ys zs)

  open-up : {xs ys zs : List (Var n)} → Mixed t xs ys zs → Opened xs ys zs
  open-up none        = tt , tt
  open-up (left e m)  = inl (refl , e , m)
  open-up (right e m) = inr (refl , e , m)

  -- Three lists in one, taken together in another way
  Other : List (Var n) → List (Var n) → List (Var n) → List (Var n) → Set
  Other xs ys rs zs = Σ (List (Var n)) λ qs → Mixed t ys rs qs × Mixed t xs qs zs

  other-way : {xs ys rs ms zs : List (Var n)} → Mixed t xs ys ms → Mixed t ms rs zs → Other xs ys rs zs
  other-way {xs} {ys} p none = by xs ys (open-up p)
    where
    by : (xs ys : List (Var n)) → Nil xs × Nil ys → Other xs ys [] []
    by []      []      _        = [] , none , none
    by []      (_ ∷ _) (_ , ())
    by (_ ∷ _) _       (() , _)
  other-way p (right e q) = let qs , a , b = other-way p q ; f , g = from-sides _ p e in _ , right g a , right f b
  other-way {xs} {ys} {rs} p (left {i} {ms} {zs = zs} e q) = by xs ys (open-up p)
    where
    by : (xs ys : List (Var n)) → Opened xs ys (i ∷ ms) → Other xs ys rs (i ∷ zs)
    by (x ∷ xs) ys       (inl (refl , d , p)) = let qs , a , b = other-way p q in qs , a , left (from-whole _ a d e) b
    by []       ys       (inl ())
    by xs       (y ∷ ys) (inr (refl , d , p)) = let qs , a , b = other-way p q in _ , left e a , right d b
    by xs       []       (inr ())

  only-right : (ys zs : List (Var n)) → Mixed t [] ys zs → ys ≡ zs
  only-right ys zs m = by ys zs (open-up m)
    where
    by : (ys zs : List (Var n)) → Opened [] ys zs → ys ≡ zs
    by []       []       _                    = refl
    by (_ ∷ _)  []       (_ , ())
    by (y ∷ ys) (z ∷ zs) (inr (refl , _ , m)) = cong (y ∷_) (only-right ys zs m)
    by []       (z ∷ zs) (inr ())
    by _        (z ∷ zs) (inl ())

  ----------------------------------------------------------------------
  -- 2. Regions

  All-from : Var n → List (List (Var n)) → Set
  All-from i []       = ⊤
  All-from i (g ∷ gs) = (from-all t i g ≡ true) × All-from i gs

  private
    beside-from : (i : Var n) (g : List (Var n)) (b : Bool) (r : Grown n) → from-all t i g ≡ true → All-from i (with-own r) → All-from i (with-own (beside g b r))
    beside-from i g true  (grown h hs) e (a , as) = a , e , as
    beside-from i g false (grown h hs) e (a , as) = from-both i h g a e , as

    grow-from : (i j : Var n) (gs : List (List (Var n))) → apart t j i ≡ true → All-from i gs → All-from i (with-own (grow t j gs))
    grow-from i j []       e _        = cong (λ d → choose d true false) e , tt
    grow-from i j (g ∷ gs) e (a , as) = beside-from i g (from-all t j g) (grow t j gs) a (grow-from i j gs e as)

  regions-from : (i : Var n) (ms : List (Var n)) → from-all t i ms ≡ true → All-from i (regions-of t ms)
  regions-from i []       e = tt
  regions-from i (m ∷ ms) e = let a , b = both-yes _ _ e in grow-from i m (regions-of t ms) a (regions-from i ms b)

  -- The same region of the newest member, and the others mixed with these
  data Like (ks : List (List (Var n))) : Grown n → Grown n → Set where
    like : {h : List (Var n)} {hs rs : List (List (Var n))} → Mix hs ks rs → Like ks (grown h hs) (grown h rs)

  grow-mixed : (i : Var n) {gs ks rs : List (List (Var n))} → Mix gs ks rs → All-from i ks → Like ks (grow t i gs) (grow t i rs)
  grow-mixed i none      _        = like none
  grow-mixed i (left {g} m) a     = by (from-all t i g) (grow-mixed i m a)
    where
    by : (b : Bool) {r s : Grown n} → Like _ r s → Like _ (beside g b r) (beside g b s)
    by true  (like m) = like (left m)
    by false (like m) = like m
  grow-mixed i (right {k} m) (e , a) = by (from-all t i k) e (grow-mixed i m a)
    where
    by : (b : Bool) → b ≡ true → {r s : Grown n} → Like _ r s → Like _ r (beside k b s)
    by true  _ (like m) = like (right m)
    by false ()

  owned : {ks : List (List (Var n))} {r s : Grown n} → Like ks r s → Mix (with-own r) ks (with-own s)
  owned (like m) = left m

turned : {xs ys zs : List A} → Mix xs ys zs → Mix ys xs zs
turned none      = none
turned (left m)  = right (turned m)
turned (right m) = left (turned m)

-- The regions of two sides that are apart
regions-mixed : (t : Ledger n) {xs ys zs : List (Var n)} → Mixed t xs ys zs → Mix (regions-of t xs) (regions-of t ys) (regions-of t zs)
regions-mixed t none             = none
regions-mixed t (left {i} {ys = ys} e m)  = owned t (grow-mixed t i (regions-mixed t m) (regions-from t i ys e))
regions-mixed t (right {i} {xs = xs} e m) = turned (owned t (grow-mixed t i (turned (regions-mixed t m)) (regions-from t i xs e)))

------------------------------------------------------------------------
-- 3. Their sum

private
  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

plus-assoc : (k l m : Limits) → plus (plus k l) m ≡ plus k (plus l m)
plus-assoc k l m = cong₂ from-to (+-assoc (lowest k) (lowest l) (lowest m)) (+-assoc (highest k) (highest l) (highest m))

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where

  size-mixed : {xs ys zs : List A} → Mix xs ys zs → size zs ≡ size xs + size ys
  size-mixed none      = refl
  size-mixed (left m)  = cong suc (size-mixed m)
  size-mixed {xs = xs} {ys = y ∷ ys} (right m) = trans (cong suc (size-mixed m)) (swapped 1 (size xs) (size ys))

  sum-mixed : {gs hs rs : List (List (Var n))} → Mix gs hs rs → all-in which ns t rs ≡ plus (all-in which ns t gs) (all-in which ns t hs)
  sum-mixed none      = refl
  sum-mixed (left {g} {xs = gs} {ys = hs} m) = trans (cong (plus (limits-in which ns t g)) (sum-mixed m)) (sym (plus-assoc (limits-in which ns t g) (all-in which ns t gs) (all-in which ns t hs)))
  sum-mixed (right {h} {xs = gs} {ys = hs} m) = trans (cong (plus (limits-in which ns t h)) (sum-mixed m)) (between (limits-in which ns t h) (all-in which ns t gs) (all-in which ns t hs))
    where
    between : (k l m : Limits) → plus k (plus l m) ≡ plus l (plus k m)
    between k l m = cong₂ from-to (swapped (lowest k) (lowest l) (lowest m)) (swapped (highest k) (highest l) (highest m))

  tally-mixed : {xs ys zs : List (Var n)} → Mixed t xs ys zs → tally which ns t zs ≡ both (tally which ns t xs) (tally which ns t ys)
  tally-mixed m = cong₂ _,_ (size-mixed (regions-mixed t m)) (sum-mixed (regions-mixed t m))

  ----------------------------------------------------------------------
  -- 4. All parts

  -- These parts are of these members: each part is apart from the others, and has the right numbers.
  data Parts : List (Var n) → List (Part n) → Set where
    none : Parts [] []
    one  : {xs ys zs : List (Var n)} {k : Tally} {ps : List (Part n)} → Mixed t xs ys zs → k ≡ tally which ns t xs → Parts ys ps → Parts zs (held xs k ∷ ps)

  -- The sum of the parts is that of the regions of all.
  parts-total : {ms : List (Var n)} {ps : List (Part n)} → Parts ms ps → total ps ≡ tally which ns t ms
  parts-total none        = refl
  parts-total (one m e p) = trans (cong₂ both e (parts-total p)) (sym (tally-mixed m))

  -- Parts of parts
  parts-both : {xs ys zs : List (Var n)} {ps qs : List (Part n)} → Mixed t xs ys zs → Parts xs ps → Parts ys qs → Parts zs (ps ++ qs)
  parts-both m none        b = subst (λ ms → Parts ms _) (only-right t _ _ m) b
  parts-both m (one d e a) b = let qs , f , g = other-way t d m in one g e (parts-both f a b)

  part-right : (ms : List (Var n)) → Parts ms (part-of which ns t ms ∷ [])
  part-right ms = one (alone t ms) refl none

  can-mixed : (p : Var n → Bool) (ms : List (Var n)) → can-part t p ms ≡ true → Mixed t (those p ms) (not-those p ms) ms
  can-mixed p []       e = none
  can-mixed p (i ∷ ms) e = let a , b = both-yes _ _ e in by (p i) a (can-mixed p ms b)
    where
    by : (d : Bool) → from-all t i (choose d (not-those p ms) (those p ms)) ≡ true → Mixed t (those p ms) (not-those p ms) ms →
         Mixed t (choose d (i ∷ those p ms) (those p ms)) (choose d (not-those p ms) (i ∷ not-those p ms)) (i ∷ ms)
    by true  = left
    by false = right

  cut-right : (gs : List (List (Var n))) (ms : List (Var n)) → Parts ms (cut-into which ns t gs ms)
  cut-right []           ms = part-right ms
  cut-right (g ∷ [])     ms = part-right ms
  cut-right (g ∷ h ∷ gs) ms = by (can-part t (is-in g) ms) refl (cut-right (h ∷ gs) (not-those (is-in g) ms))
    where
    others = cut-into which ns t (h ∷ gs) (not-those (is-in g) ms)
    by : (d : Bool) → can-part t (is-in g) ms ≡ d → Parts (not-those (is-in g) ms) others → Parts ms (choose d (part-of which ns t (those (is-in g) ms) ∷ others) (part-of which ns t ms ∷ []))
    by true  e p = one (can-mixed (is-in g) ms e) refl p
    by false _ _ = part-right ms
