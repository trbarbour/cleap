{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A: the walk of `late 1 (suc n) 2` with fuel one, for any budget and any list of
-- keys. There are four checks before the walk ends or goes into `x`. The first three ask
-- nothing that can't hold. What they leave unread decides what the last one can see.
module CA27A.Walk where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Meaning.Demand using (_▸_; nat; here; there)
open import Search.Programs using (numᴸ)
open import CA13H.Language renaming (Var to Unknown)
open import CA13H.Query using (run)
open import CA13H.Store using (Store; In; start-all)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune
open import CA15E.Sound using (Each; each-++; row)
open import CA18B.Hints hiding (at)
open import CA18B.Justified using (Known-key; atoms-hold)
open import CA18B.Numbers using (Has)
open import CA19F.Program using (Point)
open import CA20F.Enough using (finds)
open import CA20F.Use using (report-with)
open import CA22L.Cost using (Once)
open import CA25A.Controls using (ways; x₀; y₀)
open import CA25A.Twins using (count-of; told-lone; places)
open import CA27A.Family
open import CA27A.Steps

------------------------------------------------------------------------
-- 1. Lengths

-- What is left of `l` constraints after a check with the budget `k`
less : Nat → Nat → Nat
less l       zero    = l
less zero    (suc k) = zero
less (suc l) (suc k) = less l k

count-rest : {B : Set} (k : Nat) (xs : List B) → count-of (rest k xs) ≡ less (count-of xs) k
count-rest zero    xs       = refl
count-rest (suc k) []       = refl
count-rest (suc k) (_ ∷ xs) = count-rest k xs

count-++ : {B : Set} (xs ys : List B) → count-of (xs ++ ys) ≡ count-of xs + count-of ys
count-++ []       ys = refl
count-++ (_ ∷ xs) ys = cong suc (count-++ xs ys)

-- What three checks leave, if each hint has `f` constraints and the decision adds one
unread₁ unread : (f k : Nat) → Nat
unread₁ f k = less f k
unread  f k = less (less (unread₁ f k + 1) k + f) k

private
  differ : {b : Bool} → b ≡ true → b ≡ false → ⊥
  differ refl ()

------------------------------------------------------------------------
-- 2. Satisfied problems

module _ (n : Nat) (ρ : Val n) where

  all-++ : (cs ds : Problem n) → All n ρ cs → All n ρ ds → All n ρ (cs ++ ds)
  all-++ []       ds _       b = b
  all-++ (_ ∷ cs) ds (p , a) b = p , all-++ cs ds a b

  all-first : (k : Nat) (cs : Problem n) → All n ρ cs → All n ρ (first k cs)
  all-first zero    cs       _       = tt
  all-first (suc k) []       _       = tt
  all-first (suc k) (_ ∷ cs) (p , a) = p , all-first k cs a

  all-rest : (k : Nat) (cs : Problem n) → All n ρ cs → All n ρ (rest k cs)
  all-rest zero    cs       a       = a
  all-rest (suc k) []       a       = tt
  all-rest (suc k) (_ ∷ cs) (_ , a) = all-rest k cs a

  -- Only what is looked at has to be satisfied.
  first-++ : (k : Nat) (cs ds : Problem n) → k ≤ count-of cs → All n ρ cs → All n ρ (first k (cs ++ ds))
  first-++ zero    cs       ds _ _       = tt
  first-++ (suc k) (_ ∷ cs) ds h (p , a) = p , first-++ k cs ds h a

------------------------------------------------------------------------
-- 3. How a report ends

record Seen {n : Nat} {A : Set} (R : Report n A) (w : Status) (ps : List (Nat × Decisions)) : Set where
  constructor seen
  field
    found-none : found R ≡ []
    walked-is  : walked R ≡ w
    skipped-at : places (skipped R) ≡ ps
open Seen public

-- What a report says that doesn't depend on the numbers of visits and constraints
Steady : {n : Nat} {A : Set} → (Report n A → Set) → Set
Steady {n} {A} Q = ((l : Nat) (R : Report n A) → Q R → Q (look-at l R)) × ((R : Report n A) → Q R → Q (visit R))

module _ (n : Nat) (key : Unknown n → ID) (k : Nat) {A : Set} where

  into : (Q : Report n A → Set) → Steady Q → {cs ds : Problem n} {s t : Known n} (m : Nat) (δ : Decisions) (h : Hinted n A)
       → cs ≡ ds → check n k s ds ≡ open-as t → Q (prune n key k m δ t h) → Q (enter n key k m δ s cs h)
  into Q (steady , _) {cs} {s = s} m δ h refl e q = steady _ _ (subst (λ c → Q (enterC n key k c m δ h)) (sym e) q)

  out : {cs ds : Problem n} {s : Known n} (m : Nat) (δ : Decisions) (h : Hinted n A) → cs ≡ ds → check n k s ds ≡ refuted
      → Seen (enter n key k m δ s cs h) exhausted ((m , δ) ∷ [])
  out {cs} {s = s} m δ h refl e = by (check n k s cs) e
    where
    by : (c : Checked n) → c ≡ refuted → Seen (look-at (looks n k (store s) (owed s ++ cs)) (enterC n key k c m δ h)) exhausted ((m , δ) ∷ [])
    by .refuted refl = seen refl refl refl

------------------------------------------------------------------------
-- 4. The checks

-- The one way to pay nothing: `y₀` goes to the left, and every other key to the right.
is-not : Bool → Bool
is-not true  = false
is-not false = true

value : Assignment
value i = is-not (sameID y₀ i)

module Checks (ks : List ID) (once : Once ks) (n : Nat) (knows : Each (λ f → Known-key ks (fst f)) (zeros (suc n))) (k′ : Nat) where

  N = size ks
  k = suc k′

  ρ : Val N
  ρ = row {⊤} N (key ks) value

  y : Unknown N
  y = fst (finds ks y₀ (fst knows))

  told-y : (b : Bool) → told N (key ks) k {⊤} y₀ b ≡ y is b ∷ []
  told-y b = trans (told-lone ks once y₀ b) (cong (λ m → atom m b []) (snd (finds ks y₀ (fst knows))))

  -- The hint, which comes twice
  more hint : Problem N
  more = atoms ks (ones x₀ (suc n) ++ [])
  hint = y is false ∷ more

  hint-is : atoms ks (zeros (suc n)) ≡ hint
  hint-is = cong (λ m → atom m false more) (snd (finds ks y₀ (fst knows)))

  private
    ones-hold : (m : Nat) (i : ID) → ((j : ID) → j ∈ from i m → sameID y₀ j ≡ false) → Each (Has value) (ones i m)
    ones-hold zero    i h = tt
    ones-hold (suc m) i h = cong is-not (h i (inl refl)) , ones-hold m (next i) (λ j e → h j (inr e))

    count-atoms : (fs : List (ID × Bool)) → Each (λ f → Known-key ks (fst f)) fs → count-of (atoms ks fs) ≡ count-of fs
    count-atoms []             _       = refl
    count-atoms ((i , b) ∷ fs) (h , r) = trans (cong (λ m → count-of (atom m b (atoms ks fs))) (snd (finds ks i h))) (cong suc (count-atoms fs r))

  hint-holds : All N ρ hint
  hint-holds = subst (All N ρ) hint-is (atoms-hold {⊤} ks value (zeros (suc n)) (refl , each-++ (ones x₀ (suc n)) (ones-hold (suc n) x₀ (x-not-y (suc n))) tt))

  count-hint : count-of hint ≡ suc (suc n)
  count-hint = trans (cong count-of (sym hint-is)) (trans (count-atoms (zeros (suc n)) knows) (cong suc (trans (count-++ (ones x₀ (suc n)) []) (trans (plus-zero _) (count-ones (suc n) x₀)))))
    where
    plus-zero : (a : Nat) → a + 0 ≡ a
    plus-zero zero    = refl
    plus-zero (suc a) = cong suc (plus-zero a)
    count-ones : (m : Nat) (i : ID) → count-of (ones i m) ≡ m
    count-ones zero    i = refl
    count-ones (suc m) i = cong suc (count-ones m (next i))

  -- The state after a check: a store that has the one way, and a debt that it satisfies
  record State (debt : Problem N) (s : Known N) : Set where
    constructor state
    field
      owes  : owed s ≡ debt
      has-ρ : In N ρ (store s)
      holds : All N ρ debt
      y-is  : (τ : Val N) → In N τ (store s) → look N τ y ≡ false
  open State public

  Goes : Problem N → Checked N → Set
  Goes debt c = Σ (Known N) λ s → (c ≡ open-as s) × State debt s

  -- 4.1 At the root the first constraint is about `y₀`.
  debt₁ debt₂ debt₃ : Problem N
  debt₁ = rest k hint
  debt₂ = rest k (debt₁ ++ y is false ∷ [])
  debt₃ = rest k (debt₂ ++ hint)

  first-check : Goes debt₁ (check N k (nothing-known N) hint)
  first-check = let passed σ e m w = pass N k ρ _ hint (start-all N ρ) (all-first N ρ k hint hint-holds) in
    known σ debt₁ , e , state refl m (all-rest N ρ k hint hint-holds) λ τ i → fst (snd (w τ i))

  -- 4.2 A check of constraints that all hold
  next-check : {debt : Problem N} {s : Known N} → State debt s → (cs : Problem N) → All N ρ cs → Goes (rest k (debt ++ cs)) (check N k s cs)
  next-check {debt} {known σ .debt} (state refl m h y-is) cs a = let b = all-++ N ρ debt cs h a ; passed σ′ e m′ w = pass N k ρ σ (debt ++ cs) m (all-first N ρ k (debt ++ cs) b) in
    known σ′ (rest k (debt ++ cs)) , e , state refl m′ (all-rest N ρ k (debt ++ cs) b) λ τ i → y-is τ (fst (w τ i))

  -- 4.3 A check that looks only at constraints that hold
  record Only (debt : Problem N) (c : Checked N) : Set where
    constructor goes
    field
      {after} : Store N
      goes-on : c ≡ open-as (known after debt)

  passes : {debt : Problem N} {s : Known N} → State debt s → (cs : Problem N) → All N ρ (first k (debt ++ cs)) → Only (rest k (debt ++ cs)) (check N k s cs)
  passes {debt} {known σ .debt} (state refl m h y-is) cs a = goes (Passed.ends-as (pass N k ρ σ (debt ++ cs) m a))

  -- 4.4 A check that comes to `y₀ = 2`'s bit
  no-y₀ : {debt : Problem N} {s : Known N} → State debt s → (x : Unknown N) → x ≡ y → (ds : Problem N) → suc (count-of debt) ≤ k
        → (check N k s (x is true ∷ ds) ≡ refuted) × (looks N k (store s) (owed s ++ x is true ∷ ds) ≡ suc (count-of debt))
  no-y₀ {debt} {known σ .debt} (state refl m h y-is) .y refl ds l = refute N k ρ σ debt ds (y is true) l m h λ τ i _ e → differ e (y-is τ i)

  count₁ : count-of debt₁ ≡ unread₁ (suc (suc n)) k
  count₁ = trans (count-rest k hint) (cong (λ f → less f k) count-hint)

  count₃ : count-of debt₃ ≡ unread (suc (suc n)) k
  count₃ = trans (count-rest k (debt₂ ++ hint)) (cong (λ l → less l k) (trans (count-++ debt₂ hint) (two
    (trans (count-rest k (debt₁ ++ y is false ∷ [])) (cong (λ l → less l k) (trans (count-++ debt₁ _) (cong (_+ 1) count₁)))) count-hint)))
    where
    two : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    two refl refl = refl

  s₁ = fst first-check
  second-check = next-check (snd (snd first-check)) (y is false ∷ []) (refl-y , tt)
    where
    refl-y : look N ρ y ≡ false
    refl-y = fst hint-holds
  s₂ = fst second-check
  third-check = next-check (snd (snd second-check)) hint hint-holds
  s₃ = fst third-check

  -- 4.5 The debt before the last check, if the hint is at least the budget and the first two
  -- checks leave less than one budget: the last bits of `x`, in their order.
  debt₃-is : suc (count-of debt₁) ≤ k → (a : Nat) → k′ + a ≡ suc n → debt₃ ≡ atoms ks (ones (skips k′ x₀) a ++ [])
  debt₃-is l a e = trans (cong (λ d → rest k (d ++ hint)) (none _ (trans (count-rest k (debt₁ ++ y is false ∷ [])) (small (count-of (debt₁ ++ y is false ∷ [])) k (subst (_≤ k) (sym (trans (count-++ debt₁ (y is false ∷ [])) (plus-one (count-of debt₁)))) l)))))
    (trans (cong (λ m → rest k′ (atoms ks (ones x₀ m ++ []))) (sym e)) (bits-left k′ a x₀ (subst (λ m → Each (λ f → Known-key ks (fst f)) (ones x₀ m ++ [])) (sym e) (snd knows))))
    where
    none : (cs : Problem N) → count-of cs ≡ 0 → cs ≡ []
    none []      _ = refl
    none (_ ∷ _) ()
    small : (a k : Nat) → a ≤ k → less a k ≡ 0
    small zero    zero    _ = refl
    small zero    (suc k) _ = refl
    small (suc a) (suc k) h = small a k h
    plus-one : (a : Nat) → a + 1 ≡ suc a
    plus-one zero    = refl
    plus-one (suc a) = cong suc (plus-one a)
    bits-left : (a b : Nat) (i : ID) → Each (λ f → Known-key ks (fst f)) (ones i (a + b) ++ []) → rest a (atoms ks (ones i (a + b) ++ [])) ≡ atoms ks (ones (skips a i) b ++ [])
    bits-left zero    b i _       = refl
    bits-left (suc a) b i (h , r) = trans (cong (λ m → rest (suc a) (atom m true (atoms ks (ones (next i) (a + b) ++ [])))) (snd (finds ks i h))) (bits-left a b (next i) r)

  ----------------------------------------------------------------------
  -- 5. The report. Its last check, after `y₀ = 0`, is about the first key of the list.

  last : Problem N
  last = impossible N

  the-report : Report N (Nat × Nat)
  the-report = report-with k 1 ks 1 (at-guard (suc n))

  private
    A = Nat × Nat
    δ₀ δ₁ : Decisions
    δ₀ = (y₀ , false) ∷ []
    δ₁ = (y₀ , true) ∷ []

    places-++ : (us ws : List (Skip N A)) → places (us ++ ws) ≡ places us ++ places ws
    places-++ []       ws = refl
    places-++ (u ∷ us) ws = cong (_ ∷_) (places-++ us ws)

    beside-seen : {R Q : Report N A} {w v : Status} {ps qs : List (Nat × Decisions)} → Seen R w ps → Seen Q v qs → Seen (beside R Q) (both w v) (ps ++ qs)
    beside-seen {R} {Q} (seen f w p) (seen g v q) = seen (two _++_ f g) (two both w v) (trans (places-++ (skipped R) (skipped Q)) (two _++_ p q))
      where
      two : {B C D : Set} (f : B → C → D) {x x′ : B} {y y′ : C} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
      two f refl refl = refl

    steady-seen : {w : Status} {ps : List (Nat × Decisions)} → Steady {N} {A} (λ R → Seen R w ps)
    steady-seen = (λ { l R (seen a b c) → seen a b c }) , λ { R (seen a b c) → seen a b c }

    steady-cut : Steady {N} {A} (λ R → walked R ≡ cut)
    steady-cut = (λ l R e → e) , λ R e → e

    γ = Point.numbers (at-guard (suc n))
    says-one   = trans (cong (announce ks) (hint-one n)) hint-is
    says-two   = trans (cong (announce ks) (hint-two n)) hint-is
    says-three = cong (announce ks) (hint-three n)

    c₁ = fst (snd first-check)
    c₂ = fst (snd second-check)
    c₃ = fst (snd third-check)

    -- The tree: the test reads `y`, `y` and `x`.
    T = observePair (Point.after (at-guard (suc n)))
    its-y its-x : Item (ways ▸ nat ▸ nat)
    its-y = Item.at here
    its-x = Item.at (there here)

    below : List (Item (ways ▸ nat ▸ nat)) → Natᴸ → Hinted N A
    below us a = number-tree γ ks T (just 1) a us

    zero-side two-side : Hinted N A
    zero-side = items-tree γ ks T (just 1) (its-y ∷ its-x ∷ [])
    two-side  = below (its-y ∷ its-x ∷ []) (numᴸ 2)

    after-zero after-two : Report N A
    after-zero = enter N (key ks) k 0 δ₀ s₁ (told N (key ks) k {A} y₀ false) zero-side
    after-two  = enter N (key ks) k 0 δ₁ s₁ (told N (key ks) k {A} y₀ true) two-side

    whole : (Q : Report N A → Set) → Steady Q → Q (beside after-zero after-two) → Q the-report
    whole Q st q = into N (key ks) k Q st {s = nothing-known N} 1 [] (choice y₀ zero-side two-side) says-one c₁ (snd st _ q)

    at-x : Hinted N A
    at-x = below [] (X x₀ (suc n))

    -- `y₀ = 0`, up to the last check
    down : (Q : Report N A → Set) → Steady Q → Q (enter N (key ks) k 0 δ₀ s₃ (announce ks (bits γ (just 1) (its-x ∷ []))) at-x) → Q after-zero
    down Q st q = into N (key ks) k Q st {s = s₁} 0 δ₀ zero-side (told-y false) c₂
      (into N (key ks) k Q st {s = s₂} 0 δ₀ (choice y₀ (items-tree γ ks T (just 1) (its-x ∷ [])) (below (its-x ∷ []) (numᴸ 2))) says-two c₃ (snd st _ q))

    -- If the last check passes, the walk is cut at `x₀`.
    cut-there : {t : Known N} → check N k s₃ last ≡ open-as t → Seen after-zero cut []
    cut-there e = down (λ R → Seen R cut []) steady-seen (into N (key ks) k (λ R → Seen R cut []) steady-seen {s = s₃} 0 δ₀ at-x says-three e (seen refl refl refl))

    skipped-there : check N k s₃ last ≡ refuted → Seen after-zero exhausted ((0 , δ₀) ∷ [])
    skipped-there e = down (λ R → Seen R exhausted ((0 , δ₀) ∷ [])) steady-seen (out N (key ks) k {s = s₃} 0 δ₀ at-x says-three e)

    -- `y₀ = 2` contradicts the hint. The check sees it if the first one left little.
    skipped-two : suc (count-of debt₁) ≤ k → Seen after-two exhausted ((0 , δ₁) ∷ [])
    skipped-two l = out N (key ks) k {s = s₁} 0 δ₁ two-side (told-y true) (fst (no-y₀ (snd (snd first-check)) y refl [] l))

  -- The verdict's part of the walk
  walks-in : {t : Known N} → check N k s₃ last ≡ open-as t → walked the-report ≡ cut
  walks-in e = whole (λ R → walked R ≡ cut) steady-cut (cong (λ w → both w (walked after-two)) (walked-is (cut-there e)))

  walks-in-once : {t : Known N} → check N k s₃ last ≡ open-as t → suc (count-of debt₁) ≤ k → Seen the-report cut ((0 , δ₁) ∷ [])
  walks-in-once e l = whole (λ R → Seen R cut ((0 , δ₁) ∷ [])) steady-seen (beside-seen (cut-there e) (skipped-two l))

  skips-both : check N k s₃ last ≡ refuted → suc (count-of debt₁) ≤ k → Seen the-report exhausted ((0 , δ₀) ∷ (0 , δ₁) ∷ [])
  skips-both e l = whole (λ R → Seen R exhausted ((0 , δ₀) ∷ (0 , δ₁) ∷ [])) steady-seen (beside-seen (skipped-there e) (skipped-two l))

------------------------------------------------------------------------
-- 6. The last check. It has the contradiction about the first key of the list behind
-- the debt, so what it sees depends on that key. `g` is what is still unread.

module _ (ks : List ID) where

  -- The first key is `y₀`: its first half contradicts the store.
  module Led-by-y (once : Once (y₀ ∷ ks)) (n : Nat) (knows : Each (λ f → Known-key (y₀ ∷ ks) (fst f)) (zeros (suc n))) (k′ : Nat) where
    open Checks (y₀ ∷ ks) once n knows k′ public
    private
      g = count-of debt₃
      S = snd (snd third-check)
      just-of : {a b : Unknown N} → just a ≡ just b → a ≡ b
      just-of e = cong (λ { (just x) → x ; nothing → inl tt }) e

    last-refutes : suc g ≤ k → (check N k s₃ last ≡ refuted) × (looks N k (store s₃) (owed s₃ ++ last) ≡ suc g)
    last-refutes l = no-y₀ S (inl tt) (just-of (snd (finds (y₀ ∷ ks) y₀ (fst knows)))) (inl tt is false ∷ []) l

    last-passes : k ≤ g → Only (rest k (debt₃ ++ last)) (check N k s₃ last)
    last-passes l = passes S last (first-++ N ρ k debt₃ last l (holds S))

  -- The first key is `x₀`: only the second half contradicts the first one.
  module Led-by-x (once : Once (x₀ ∷ ks)) (n : Nat) (knows : Each (λ f → Known-key (x₀ ∷ ks) (fst f)) (zeros (suc n))) (k′ : Nat) where
    open Checks (x₀ ∷ ks) once n knows k′ public
    private
      g = count-of debt₃
      S = snd (snd third-check)
      half : Problem N
      half = debt₃ ++ inl tt is true ∷ []
      half-holds : All N ρ half
      half-holds = all-++ N ρ debt₃ _ (holds S) (atoms-hold {⊤} (x₀ ∷ ks) value ((x₀ , true) ∷ []) (refl , tt))
      count-half : count-of half ≡ suc g
      count-half = trans (count-++ debt₃ _) (plus-one g)
        where
        plus-one : (a : Nat) → a + 1 ≡ suc a
        plus-one zero    = refl
        plus-one (suc a) = cong suc (plus-one a)
      split : half ++ inl tt is false ∷ [] ≡ debt₃ ++ last
      split = move debt₃
        where
        move : (cs : Problem N) → (cs ++ inl tt is true ∷ []) ++ inl tt is false ∷ [] ≡ cs ++ last
        move []       = refl
        move (c ∷ cs) = cong (c ∷_) (move cs)

    last-refutes : suc (suc g) ≤ k → (check N k s₃ last ≡ refuted) × (looks N k (store s₃) (owed s₃ ++ last) ≡ suc (suc g))
    last-refutes l = subst (λ cs → (result (run N k (store s₃) cs) ≡ refuted) × (looks N k (store s₃) cs ≡ suc (suc g))) (sym (trans (cong (_++ last) (owes S)) (sym split)))
      (let e , c = refute N k ρ (store s₃) half [] (inl tt is false) (subst (λ m → suc m ≤ k) (sym count-half) l) (has-ρ S) half-holds
                     (λ τ _ a e → differ (told-half debt₃ τ a) e) in e , trans c (cong suc count-half))
      where
      told-half : (cs : Problem N) (τ : Val N) → All N τ (cs ++ inl tt is true ∷ []) → look N τ (inl tt) ≡ true
      told-half []       τ (e , _) = e
      told-half (_ ∷ cs) τ (_ , a) = told-half cs τ a

    last-passes : k ≤ suc g → Only (rest k (debt₃ ++ last)) (check N k s₃ last)
    last-passes l = passes S last (seen-half l)
      where
      seen-half : k ≤ suc g → All N ρ (first k (debt₃ ++ last))
      seen-half l = subst (λ cs → All N ρ (first k cs)) split (first-++ N ρ k half _ (subst (k ≤_) (sym count-half) l) half-holds)

    -- If the budget ends with the first half, the second one is all that is left.
    last-ends-there : g ≡ k′ → (Σ (Store N) λ σ → check N k s₃ last ≡ open-as (known σ (inl tt is false ∷ []))) × (looks N k (store s₃) (owed s₃ ++ last) ≡ k)
    last-ends-there e = (Only.after P , trans (Only.goes-on P) (cong (λ c → open-as (known (Only.after P) c)) (one-left debt₃ k′ e))) ,
      trans (cong (λ d → looks N k (store s₃) (d ++ last)) (owes S)) (trans (cong (looks N k (store s₃)) (sym split))
        (looks-all N k ρ (store s₃) (half ++ inl tt is false ∷ []) (longer k half (inl tt is false ∷ []) (subst (k ≤_) (sym count-half) l)) (has-ρ S) (first-++ N ρ k half _ (subst (k ≤_) (sym count-half) l) half-holds)))
      where
      l : k ≤ suc g
      l = subst (λ m → k ≤ suc m) (sym e) (≤-refl k)
      P = last-passes l
      one-left : (cs : Problem N) (a : Nat) → count-of cs ≡ a → rest (suc a) (cs ++ last) ≡ inl tt is false ∷ []
      one-left []       .0 refl = refl
      one-left (_ ∷ cs) .(suc _) refl = one-left cs _ refl
      longer : (a : Nat) (cs ds : Problem N) → a ≤ count-of cs → a ≤ count-of (cs ++ ds)
      longer zero    cs       ds h = tt
      longer (suc a) (_ ∷ cs) ds h = longer a cs ds h
