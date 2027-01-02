{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: CA37A's and CA37Q's theorems about routes, from the three public statements. The proofs follow the landed ones. `same?` is CA37A's own
-- public name for a test that its running code uses. Nothing else comes from a module that reads private definitions, apart from that code itself.
module CA38P.Route where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_)
open import CA34A.Asked using (Question; x-is; y-below-x) renaming (Said to Answers)
open import CA35B.Depths hiding (choose)
open import CA35B.Language
open import CA36A.Select
open import CA36A.Wider using (Single; single-guard; or-pair; pair-at) renaming (decide to decide-wide)
open import CA37A.Hidden using (same?)
open import CA37A.Lists
open import CA37A.Select using (Route; names; guard; no-route; mark; marked; unmarked; candidate; or-guard; tries; after-names; or-names; quick; route-of)
open import CA37A.Table using (Table; table; any; lines; zip; sweep; row-right; if-right; conclude; decide)
open import CA37B.Choose using (selected; beside; beyond; choose; widen) renaming (Route to Proved)
open import CA37B.Rows using (sound-at)
open import CA37Q.Same using (as-route)
open import CA37Q.Wide
open import CA38P.Statements

private
  both≡ : {A B C : Set} (f : A → B → C) {a a′ : A} {c c′ : B} → a ≡ a′ → c ≡ c′ → f a c ≡ f a′ c′
  both≡ f refl refl = refl

------------------------------------------------------------------------
-- 1. What the table decides is what `names?` finds (CA37A.Table).

private
  zip-upto : {A B : Set} (f : Nat → A) (g : Nat → B) (n : Nat) → zip (upto n f) (upto n g) ≡ upto n (λ i → f i , g i)
  zip-upto f g zero    = refl
  zip-upto f g (suc n) = cong ((f 0 , g 0) ∷_) (zip-upto (later f) (later g) n)

  sweep-is : (q : Nat → Question) (f : Nat → Maybe Bool) (n : Nat) (l : Answers) → sweep (first n q) (first n f) l ≡ answers q f n l
  sweep-is q f zero    l = refl
  sweep-is q f (suc n) l = trans at-front (trans (sweep-is (later q) (later f) n (in-front-of (q 0) (f 0) l)) (sym (last-first n)))
    where
    at-front : sweep (first (suc n) q) (first (suc n) f) l ≡ sweep (first n (later q)) (first n (later f)) (in-front-of (q 0) (f 0) l)
    at-front with f 0
    ... | nothing    = refl
    ... | just false = refl
    ... | just true  = refl
    last-first : (n : Nat) → answers q f (suc n) l ≡ answers (later q) (later f) n (in-front-of (q 0) (f 0) l)
    last-first zero    = refl
    last-first (suc n) = cong (in-front-of (q (suc n)) (f (suc n))) (last-first n)

  equal-is : (a c : Bool) → same? a c ≡ equal? a c
  equal-is true  c = refl
  equal-is false c = refl

module _ (H : Condition) (b : Nat) where

  private
    bx by-y : Nat → Maybe Bool
    bx   = about-first H b
    by-y = about-second H b

    by-depth : table H b ≡ upto b (λ x → upto x λ k → H x (x - k))
    by-depth = upto≡ b λ x _ → down-is x (H x)

    any-is : (x : Nat) → any (down-from x (H x)) ≡ has-y H b x
    any-is x = cong not (trans (cong none (down-is x (H x))) (trans (none-upto _ x) (sym (every-turned x λ y → not (H x y)))))

    lines-are : lines (table H b) ≡ upto b (λ x → has-y H b x , upto x λ k → H x (x - k))
    lines-are = trans (map-upto _ _ b) (upto≡ b λ x _ → both≡ _,_ (any-is x) (down-is x (H x)))

    xs-are : one-proposal b (turn (map fst (lines (table H b))) []) ≡ first b bx
    xs-are = trans (cong (one-proposal b) (trans (cong (λ ls → turn (map fst ls) []) lines-are) (trans (cong (λ l → turn l []) (map-upto fst _ b)) (turned b (has-y H b)))))
      (one-is b λ k → has-y H b (b - k))

    ys-are : proposal b (lines (table H b)) ≡ first b by-y
    ys-are = trans (cong (proposal b) lines-are) (proposal-is b (has-y H b) λ x k → H x (x - k))

    right : Bool
    right = all-of (row-right (first b by-y)) (zip (turn (kept (first b bx)) []) (table H b))

    list-is : sweep (first b λ k → x-is (b - k)) (first b bx) (sweep (first b y-below-x) (first b by-y) []) ≡ proposed-list H b
    list-is = trans (sweep-is _ bx b _) (cong (answers (λ k → x-is (b - k)) bx b) (sweep-is y-below-x by-y b []))

    right-is : right ≡ passes H b
    right-is = trans (cong (all-of (row-right (first b by-y))) zipped) (trans (all-upto _ _ b) (every≡ b λ x x≤ → trans (row x x≤ (keeps bx b (b - x))) (sym (turned-row x))))
      where
      zipped : zip (turn (kept (first b bx)) []) (table H b) ≡ upto b (λ x → keeps bx b (b - x) , upto x λ k → H x (x - k))
      zipped = trans (cong (λ l → zip l (table H b)) (trans (cong (λ l → turn l []) (kept-is b bx)) (turned b (keeps bx b)))) (trans (cong (zip _) by-depth) (zip-upto _ _ b))
      row : (x : Nat) → x ≤ b → (a : Bool) → row-right (first b by-y) (a , upto x (λ k → H x (x - k))) ≡ every x (λ k → equal? (a && keeps by-y x k) (H x (x - k)))
      row x x≤ true  = trans (agrees-is b x by-y _ x≤) (every≡ x λ k _ → equal-is (keeps by-y x k) (H x (x - k)))
      row x x≤ false = none-upto _ x
      turned-row : (x : Nat) → every x (λ y → equal? (keeps bx b (b - x) && keeps by-y x (x - y)) (H x y)) ≡ every x (λ k → equal? (keeps bx b (b - x) && keeps by-y x k) (H x (x - k)))
      turned-row x = trans (every-turned x _) (every≡ x λ k k≤ → cong (λ i → equal? (keeps bx b (b - x) && keeps by-y x i) (H x (x - k))) (back x k k≤))

    with-list : (a : Bool) → if-right a (proposed-list H b) ≡ if-it-passes H b a
    with-list true  = refl
    with-list false = refl

  from-the-table : Names-found H b → decide b (table H b) ≡ listed (names? H b)
  from-the-table n = trans (trans (cong (λ ax → conclude b (table H b) ax (proposal b (lines (table H b)))) xs-are) (cong (conclude b (table H b) (first b bx)) ys-are))
    (trans (cong (if-right right) list-is) (trans (cong (λ a → if-right a (proposed-list H b)) right-is) (trans (with-list (passes H b)) (sym n))))

------------------------------------------------------------------------
-- 2. CA36A's selection (CA37A.Select)

as-a-guard : Maybe Pair-and-names → Route
as-a-guard (just (u , v , l)) = guard u v l
as-a-guard nothing            = no-route

private
  nothing-listed : {H : Condition} {b : Nat} → No-names H b → (n : Named H b ⊎ No-names H b) → listed n ≡ nothing
  nothing-listed un (inl n) = ⊥-elim (un _ _ (exact n))
  nothing-listed un (inr _) = refl

module _ (F : Facts) where

  private
    names-of : (H : Condition) (b : Nat) → decide b (table H b) ≡ listed (names? H b)
    names-of H b = from-the-table H b (names-found F H b)

    one-candidate : (H K : Condition) (u v : Nat) → ((x y : Nat) → (K x y && holds (not-both u v) x y) ≡ H x y) → (r : Request) (b : Nat) → No-names H b
                  → candidate r b (table H b) u v (K u v) ≡ listed (names? K b)
    one-candidate H K u v h r b un = by (K u v) refl
      where
      by : (w : Bool) → K u v ≡ w → candidate r b (table H b) u v w ≡ listed (names? K b)
      by true  t = trans (cong (decide b) (marked H K u v h t b)) (names-of K b)
      by false t = trans (sym (nothing-listed un (names? H b))) (trans (sym (names-of H b)) (trans (cong (decide b) (sym (unmarked H K u v h t b))) (names-of K b)))

    or-first : (r : Request) (b u v : Nat) (m : Maybe Answers) (p : Maybe Pair-and-names) → or-guard r b u v m (as-a-guard p) ≡ as-a-guard (or-else (at u v m) p)
    or-first r b u v (just l) p = refl
    or-first r b u v nothing  p = refl

    tries-are : (r : Request) (b : Nat) → No-names (meant r) b → (l : Request) → ((u v : Nat) → not-both u v ∈ l → not-both u v ∈ r)
              → tries r b (table (meant r) b) l ≡ as-a-guard (first-exclusion r b l)
    tries-are r b un []                 h = refl
    tries-are r b un (x-equals _ ∷ l)   h = tries-are r b un l λ u v i → h u v (inr i)
    tries-are r b un (x-differs _ ∷ l)  h = tries-are r b un l λ u v i → h u v (inr i)
    tries-are r b un (y-equals _ ∷ l)   h = tries-are r b un l λ u v i → h u v (inr i)
    tries-are r b un (y-differs _ ∷ l)  h = tries-are r b un l λ u v i → h u v (inr i)
    tries-are r b un (y-less _ ∷ l)     h = tries-are r b un l λ u v i → h u v (inr i)
    tries-are r b un (y-not-less _ ∷ l) h = tries-are r b un l λ u v i → h u v (inr i)
    tries-are r b un (not-both u v ∷ l) h = trans
      (both≡ (or-guard r b u v) (one-candidate (meant r) (meant (without u v r)) u v (guarded u v r (h u v (inl refl))) r b un) (tries-are r b un l λ u v i → h u v (inr i)))
      (or-first r b u v (listed (names? (meant (without u v r)) b)) (first-exclusion r b l))

    -- What is planned after a refusal of names is the route.
    no-names-there : {r : Request} {b : Nat} → No-names (meant r) b → (q : Selected r b) → as-a-guard (planned q) ≡ route-of q
    no-names-there un (inl (by-names n , _))           = ⊥-elim (un _ _ (exact n))
    no-names-there un (inl (by-guard _ _ _ _ _ _ , _)) = refl
    no-names-there un (inl (no-way _ , ()))
    no-names-there un (inr _)                          = refl

    then-tries : (r : Request) (b : Nat) (un : No-names (meant r) b) → tries r b (table (meant r) b) r ≡ route-of (from-plan r b (no-way un))
    then-tries r b un = trans (tries-are r b un r λ _ _ i → i) (trans (cong as-a-guard (sym (guard-found F r b un))) (no-names-there un (from-plan r b (no-way un))))

  quick-is : (r : Request) (b : Nat) → quick r b ≡ route-of (select r b)
  quick-is r b = trans (cong (or-names r b (table (meant r) b)) (names-of (meant r) b)) go
    where
    go : or-names r b (table (meant r) b) (listed (names? (meant r) b)) ≡ route-of (select r b)
    go with names? (meant r) b
    ... | inl n  = refl
    ... | inr un with split r | splits r
    ...   | nothing             | _ = then-tries r b un
    ...   | just (u , v , rest) | h rewrite one-candidate (meant r) (meant rest) u v h r b un with names? (meant rest) b
    ...     | inl n = refl
    ...     | inr _ = then-tries r b un

------------------------------------------------------------------------
-- 3. CA37B's choice (CA37Q.Same)

  private
    first-same : {A : Set} (m : Nat) (h k : Nat → Maybe A) → ((i : Nat) → h i ≡ k i) → first-up m h ≡ first-of m k
    first-same zero    h k e = e 0
    first-same (suc m) h k e = trans (by (h 0)) (both≡ or-else (e 0) (first-same m (λ i → h (suc i)) (λ i → k (suc i)) λ i → e (suc i)))
      where
      by : (a : Maybe _) → or-later m (λ i → h (suc i)) a ≡ or-else a (first-up m λ i → h (suc i))
      by (just _) = refl
      by nothing  = refl

    itself : (u v : Nat) → pair-at u v u v ≡ true
    itself u v = trans (cong (_&& (v == v)) (same u)) (same v)
      where
      same : (n : Nat) → (n == n) ≡ true
      same zero    = refl
      same (suc n) = same n

    one-pair : (H : Condition) (b u v : Nat) → beside-at b (table H b) u v (H u v) ≡ if-unwanted H b u v (H u v)
    one-pair H b u v = by (H u v) refl
      where
      K = or-pair u v H
      same-at : (m : Maybe Answers) → with-pair u v m ≡ at u v m
      same-at (just _) = refl
      same-at nothing  = refl
      by : (h : Bool) → H u v ≡ h → beside-at b (table H b) u v h ≡ if-unwanted H b u v h
      by true  e = refl
      by false e = trans (same-at _) (cong (at u v) (trans (cong (decide b) (marked H K u v (sound-at H u v e) (trans (cong (_|| pair-at u v u v) e) (itself u v)) b)) (names-of K b)))

    pairs-are : (H : Condition) (b : Nat) → No-names H b → first-up b (λ u → first-up u λ v → beside-at b (table H b) u v (H u v)) ≡ beside-it (decide-wide H b)
    pairs-are H b un = trans (first-same b _ _ λ u → first-same u _ _ λ v → one-pair H b u v) (sym (pair-found F H b un))

    same-guard : (r : Request) (b : Nat) (m : Maybe Pair-and-names) → as-guard r b m ≡ as-a-guard m
    same-guard r b (just _) = refl
    same-guard r b nothing  = refl

  wide-is : (r : Request) (b : Nat) → wide r b ≡ as-route (choose r b)
  wide-is r b = trans (cong (or-beside r b (table H b)) (quick-is r b)) (by (select r b))
    where
    H = meant r
    by : (q : Selected r b) → or-beside r b (table H b) (route-of q) ≡ as-route (widen q)
    by (inl (_ , names-work _))            = refl
    by (inl (_ , guard-works _ _ _ _ _ _)) = refl
    by (inr n) = trans (same-guard r b _) (trans (cong as-a-guard (pairs-are H b (no-names n))) then-wide)
      where
      then-wide : as-a-guard (beside-it (decide-wide H b)) ≡ as-route (widen {r} {b} (inr n))
      then-wide with decide-wide H b
      ... | inl m                                = ⊥-elim (no-names n _ _ (exact m))
      ... | inr (inl (single-guard _ _ _ _ _)) = refl
      ... | inr (inr _)                          = refl
