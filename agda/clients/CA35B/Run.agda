{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: a plan is run by the search of `bundle`, or of `except` where a guard is needed. The
-- rows are those of the complete list that have the meaning of the request: all of them if the
-- search ended, some of them in order if it was cut.
module CA35B.Run where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime hiding (exact; run)
open import CA10F.Closed using (single; next)
open import CA10F.Exact using (≤-trans)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (when)
open import CA33B.Draws using (Draw; fixed; ask; rest; restC; walk-rest)
open import CA33Q.Names using (left-of; the-name; rest-is-left)
open import CA34A.Asked using (x-is; y-below-x; z-is; answer-to; names-at; found; named-deep; x-left; y-left; z-left) renaming (Said to Answers)
open import CA34A.Bundle using (weight; x-at; y-at; z-at; tree-at) renaming (searched to bundle-searched)
open import CA35B.Except using (one-down; less-by; apart)
open import CA35B.Guarded using (branches; if-apart; except-at) renaming (searched to except-searched)
open import CA35B.Depths
open import CA35B.Rows
open import CA35B.Language

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. The guard tests what `not-both` means.

private
  less-both : (m n : Nat) → less-by (suc m) (suc n) ≡ less-by m n
  less-both m zero    = refl
  less-both m (suc n) = cong one-down (less-both m n)

  no-sum : (a n : Nat) → ((a + suc n) == 0) ≡ false
  no-sum zero    n = refl
  no-sum (suc a) n = refl

apart-is : (m n : Nat) → (apart m n == 0) ≡ (m == n)
apart-is zero    zero    = refl
apart-is zero    (suc n) = no-sum (less-by 0 (suc n)) n
apart-is (suc m) zero    = refl
apart-is (suc m) (suc n) = trans (cong (_== 0) (sum≡ (less-both m n) (less-both n m))) (apart-is m n)
  where
  sum≡ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → (a + b) ≡ (a′ + b′)
  sum≡ refl refl = refl

private
  sum-is : (a b : Nat) → ((a + b) == 0) ≡ ((a == 0) && (b == 0))
  sum-is zero    b = refl
  sum-is (suc a) b = refl

  if-ok : Bool → Outcome A → Outcome A
  if-ok true  o = o
  if-ok false o = outcome [] exhausted

  by-test : (n : Nat) (o : Outcome A) → if-apart n o ≡ if-ok (not (n == 0)) o
  by-test zero    o = refl
  by-test (suc n) o = refl

  -- The guard, by the meaning of `not-both u v`
  guard-is : (u v x y : Nat) (o : Outcome A) → if-apart (apart x u + apart y v) o ≡ if-ok (holds (not-both u v) x y) o
  guard-is u v x y o = trans (by-test (apart x u + apart y v) o)
    (cong (λ b → if-ok (not b) o) (trans (sum-is (apart x u) (apart y v)) (trans (cong (_&& (apart y v == 0)) (apart-is x u)) (cong ((x == u) &&_) (apart-is y v)))))

  ok-of : (b : Bool) {o : Outcome A} {xs : List A} → Of xs o → Of (when b xs) (if-ok b o)
  ok-of true  h = h
  ok-of false h = of tt λ _ → refl

------------------------------------------------------------------------
-- 2. What is left of the three draws after names, as numbers

private
  nothing-said : (a : Nat → Maybe Bool) (m : Nat) → ((v : Nat) → a v ≡ nothing) → nums (left-of a m) ≡ down m
  nothing-said a zero    h = refl
  nothing-said a (suc m) h with a (suc m) | h (suc m)
  ... | nothing | _ = cong (suc m ∷_) (nothing-said a m h)
  ... | just _  | ()

module _ (s : Supply) (l : Answers) (b c : Nat) where

  private
    δ : Decisions
    δ = names-at s b c l

  nums-x : nums (rest δ (x-at s) b) ≡ sift (λ x → keeps (about-x l b) b (b - x)) (down b)
  nums-x = trans (cong nums (rest-is-left b (x-at s) δ (λ v → answer-to l (x-is v)) λ v i n → found s b c l (x-is v) i (the-name b (x-at s) v n)))
    (nums-left _ b)

  nums-y : (x : Nat) → nums (rest δ (y-at s) x) ≡ sift (λ y → keeps (about-y l) x (x - y)) (down x)
  nums-y x = trans (cong nums (rest-is-left x (y-at s) δ (λ v → answer-to l (y-below-x (x - v))) λ v i n → found s b c l (y-below-x (x - v)) i (cong just (sym (named-deep x (y-at s) v n)))))
    (trans (nums-left _ x) (sift-down x λ y _ → keeps-same _ _ x (x - y) λ k k< → cong (λ j → answer-to l (y-below-x j)) (back x k (before k x k<))))
    where
    before : (k n : Nat) → suc k ≤ n → k ≤ n
    before zero    n       h = tt
    before (suc k) zero    h = h
    before (suc k) (suc n) h = before k n h

  nums-z : ((v : Nat) → answer-to l (z-is v) ≡ nothing) → nums (rest δ (z-at s) c) ≡ down c
  nums-z q = trans (cong nums (rest-is-left c (z-at s) δ (λ v → answer-to l (z-is v)) λ v i n → found s b c l (z-is v) i (the-name c (z-at s) v n)))
    (nothing-said _ c q)

------------------------------------------------------------------------
-- 3. The searches of the two plans

private
  and-true : (a : Bool) → (a && true) ≡ a
  and-true true  = refl
  and-true false = refl

  -- Names for one part of the meaning, and a test behind them for the other
  tested-rows : (s : Supply) (H M g : Condition) (b t c fuel : Nat) (n : Named M b)
              → ((x y : Nat) → (M x y && g x y) ≡ H x y)
              → (K : Nat → Nat → Nat → Outcome (Nat × Nat)) → ((x y z : Nat) → Of (when (g x y) ((x + y , z) ∷ [])) (K x y z))
              → Of (wanted H b t c) (branches t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K)
  tested-rows s H M g b t c fuel n split-up K h = subst (λ xs → Of xs (branches t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K)) same (rows-of t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K (λ x y z → when (g x y) ((x + y , z) ∷ [])) h)
    where
    e = names-at s b c (list n)
    p : Nat → Bool
    p x = keeps (about-x (list n) b) b (b - x)
    q : Nat → Nat → Bool
    q x y = keeps (about-y (list n)) x (x - y)
    row : Nat → Nat → Nat → List (Nat × Nat)
    row x y z = when (t == weight x y z) (when (g x y) ((x + y , z) ∷ []))
    same : (each (nums (rest e (x-at s) b)) λ x → each (nums (rest e (y-at s) x)) λ y → each (nums (rest e (z-at s) c)) (row x y)) ≡ wanted H b t c
    same = trans (cong (λ xs → each xs λ x → each (nums (rest e (y-at s) x)) λ y → each (nums (rest e (z-at s) c)) (row x y)) (nums-x s (list n) b c))
      (trans (each≡ (sift p (down b)) λ x → trans (cong (λ xs → each xs λ y → each (nums (rest e (z-at s) c)) (row x y)) (nums-y s (list n) b c x))
        (each≡ (sift (q x) (down x)) λ y → cong (λ xs → each xs (row x y)) (nums-z s (list n) b c (quiet n))))
      (from-parts p q H g b t c
        λ x y x≤ y≤ → trans (cong (_&& g x y) (exact n x y x≤ y≤)) (split-up x y)))

-- What a plan does. A refused request gets no outcome at all.
run : {r : Request} {b : Nat} (s : Supply) → Plan r b → (t c fuel : Nat) → Maybe (Outcome (Nat × Nat))
run {b = b} s (by-names n)           t c fuel = just (search fuel (names-at s b c (list n)) (tree-at s b t c))
run {b = b} s (by-guard u v _ n _ _) t c fuel = just (search fuel (names-at s b c (list n)) (except-at s b t c u v))
run         s (no-way _)            t c fuel = nothing

interpret : (s : Supply) (r : Request) (b t c fuel : Nat) → Maybe (Outcome (Nat × Nat))
interpret s r b t c fuel = run s (plan r b) t c fuel

-- An outcome is about the rows with the meaning of the request, and no outcome means no names.
Honest : (r : Request) (b t c : Nat) → Maybe (Outcome (Nat × Nat)) → Set
Honest r b t c (just o) = Of (wanted (meant r) b t c) o
Honest r b t c nothing  = No-names (meant r) b

run-right : {r : Request} {b : Nat} (s : Supply) (p : Plan r b) (t c fuel : Nat) → Honest r b t c (run s p t c fuel)
run-right {r} {b} s (by-names n) t c fuel = subst (Of (wanted (meant r) b t c)) (sym (bundle-searched s b t c fuel _))
  (tested-rows s (meant r) (meant r) (λ _ _ → true) b t c fuel n (λ x y → and-true _) _ λ x y z → of (⊑-self ((x + y , z) ∷ [])) λ _ → refl)
run-right {r} {b} s (by-guard u v l n h _) t c fuel = subst (Of (wanted (meant r) b t c)) (sym (except-searched s b t c u v fuel _))
  (tested-rows s (meant r) (meant l) (holds (not-both u v)) b t c fuel n h _ λ x y z →
    subst (Of (when (holds (not-both u v) x y) ((x + y , z) ∷ []))) (sym (guard-is u v x y (single (x + y , z))))
      (ok-of (holds (not-both u v) x y) (of (⊑-self ((x + y , z) ∷ [])) λ _ → refl)))
run-right s (no-way un) t c fuel = un

-- The theorem, at every supply and every fuel
interpret-right : (s : Supply) (r : Request) (b t c fuel : Nat) → Honest r b t c (interpret s r b t c fuel)
interpret-right s r b t c fuel = run-right s (plan r b) t c fuel

------------------------------------------------------------------------
-- 4. How much fuel ends every search

private
  sum-up : (a b f : Nat) → (a + b) ≤ f → b ≤ f
  sum-up zero    b f       h = h
  sum-up (suc a) b zero    h = ⊥-elim h
  sum-up (suc a) b (suc f) h = ≤-up b f (sum-up a b f h)

  less-sum : (x b n : Nat) → x ≤ b → (x + n) ≤ (b + n)
  less-sum zero    zero    n h = ≤-self n
  less-sum zero    (suc b) n h = ≤-up n (b + n) (less-sum zero b n tt)
  less-sum (suc x) zero    n h = ⊥-elim h
  less-sum (suc x) (suc b) n h = less-sum x b n h

  joined-ended : (o u : Outcome A) → Exhausted (status o) → Exhausted (status u) → Exhausted (status (join o u))
  joined-ended (outcome _ exhausted) (outcome _ exhausted) _ _ = tt
  joined-ended (outcome _ exhausted) (outcome _ cut)       _ e = e
  joined-ended (outcome _ cut)       u                     e _ = e

  walk-ended : (δ : Decisions) (m n f : Nat) (s : Supply) (K : Nat → Nat → Outcome A) → (m + n) ≤ f
             → ((v g : Nat) → v ≤ m → n ≤ g → Exhausted (status (K v g))) → Exhausted (status (walk-rest f (rest δ s m) K))
  walk-ended δ zero    n f       s K h k = k 0 f tt h
  walk-ended δ (suc m) n zero    s K h k = ⊥-elim h
  walk-ended δ (suc m) n (suc f) s K h k = by (decided s δ)
    where
    deeper : (f : Nat) → (m + n) ≤ f → Exhausted (status (walk-rest f (rest δ (next s) m) K))
    deeper f h = walk-ended δ m n f (next s) K h λ v g v≤ n≤ → k v g (≤-up v m v≤) n≤
    by : (d : Maybe Bool) → Exhausted (status (walk-rest (suc f) (restC d δ s m) K))
    by (just false) = k (suc m) (suc f) (≤-self m) (≤-up n f (sum-up m n f h))
    by (just true)  = deeper (suc f) (≤-up (m + n) f h)
    by nothing      = joined-ended (K (suc m) f) (walk-rest f (rest δ (next s) m) K) (k (suc m) f (≤-self m) (sum-up m n f h)) (deeper f h)

  paid-ended : (t k : Nat) (o : Outcome A) → Exhausted (status o) → Exhausted (status (only-if t k o))
  paid-ended zero    zero    o e = e
  paid-ended zero    (suc k) o e = tt
  paid-ended (suc t) zero    o e = tt
  paid-ended (suc t) (suc k) o e = paid-ended t k o e

  branches-ended : (δ : Decisions) (s₁ s₂ s₃ : Supply) (b t c fuel : Nat) (K : Nat → Nat → Nat → Outcome A) → ((x y z : Nat) → Exhausted (status (K x y z)))
                 → (b + (b + (c + 0))) ≤ fuel → Exhausted (status (branches t (rest δ s₁ b) (rest δ s₂) (rest δ s₃ c) fuel K))
  branches-ended δ s₁ s₂ s₃ b t c fuel K e h = walk-ended δ b (b + (c + 0)) fuel s₁ _ h λ x f x≤ f≤ →
    walk-ended δ x (c + 0) f s₂ _ (≤-trans (x + (c + 0)) (b + (c + 0)) f (less-sum x b (c + 0) x≤) f≤) λ y g _ g≤ →
    walk-ended δ c 0 g s₃ _ g≤ λ z _ _ _ → paid-ended t (weight x y z) _ (e x y z)

  if-apart-ended : (n : Nat) (o : Outcome A) → Exhausted (status o) → Exhausted (status (if-apart n o))
  if-apart-ended zero    o e = tt
  if-apart-ended (suc n) o e = e

Ended : Maybe (Outcome (Nat × Nat)) → Set
Ended (just o) = Exhausted (status o)
Ended nothing  = ⊤

-- Then an outcome has exactly the wanted rows.
ends : (s : Supply) (r : Request) (b t c fuel : Nat) → (b + (b + (c + 0))) ≤ fuel → Ended (interpret s r b t c fuel)
ends s r b t c fuel h = by (plan r b)
  where
  by : (p : Plan r b) → Ended (run s p t c fuel)
  by (by-names n) = subst (λ o → Exhausted (status o)) (sym (bundle-searched s b t c fuel _)) (branches-ended _ (x-at s) (y-at s) (z-at s) b t c fuel _ (λ _ _ _ → tt) h)
  by (by-guard u v _ n _ _) = subst (λ o → Exhausted (status o)) (sym (except-searched s b t c u v fuel _))
    (branches-ended _ (x-at s) (y-at s) (z-at s) b t c fuel _ (λ x y z → if-apart-ended (apart x u + apart y v) _ tt) h)
  by (no-way _) = tt

------------------------------------------------------------------------
-- 5. The guard against a filter of the complete rows, before the sum is formed

-- The same loops, with x, y and z in each row
row-search : (s : Supply) (b t c fuel : Nat) (δ : Decisions) → Outcome Row
row-search s b t c fuel δ = branches t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel λ x y z → single (x , y , z)

on-xy : Condition → Row → Bool
on-xy H (x , y , z) = H x y

-- First the filter, then what a user sees. The status isn't touched.
filtered : (Row → Bool) → Outcome Row → Outcome (Nat × Nat)
filtered p (outcome rs q) = outcome (each (sift p rs) λ r → shown r ∷ []) q

private
  walk-through : (h : Outcome A → Outcome B) → ((o u : Outcome A) → h (join o u) ≡ join (h o) (h u)) → h (outcome [] cut) ≡ outcome [] cut
               → (f : Nat) (d : Draw) (K : Nat → Nat → Outcome A) (K′ : Nat → Nat → Outcome B) → ((v g : Nat) → h (K v g) ≡ K′ v g) → h (walk-rest f d K) ≡ walk-rest f d K′
  walk-through h j e f       (fixed v) K K′ k = k v f
  walk-through h j e zero    (ask v d) K K′ k = e
  walk-through h j e (suc f) (ask v d) K K′ k = trans (j (K v f) _) (join≡ (k v f) (walk-through h j e f d K K′ k))
    where
    join≡ : {o o′ u u′ : Outcome B} → o ≡ o′ → u ≡ u′ → join o u ≡ join o′ u′
    join≡ refl refl = refl

  paid-through : (h : Outcome A → Outcome B) → h (outcome [] exhausted) ≡ outcome [] exhausted → (t k : Nat) (o : Outcome A) → h (only-if t k o) ≡ only-if t k (h o)
  paid-through h e zero    zero    o = refl
  paid-through h e zero    (suc k) o = e
  paid-through h e (suc t) zero    o = e
  paid-through h e (suc t) (suc k) o = paid-through h e t k o

  filtered-join : (p : Row → Bool) (o u : Outcome Row) → filtered p (join o u) ≡ join (filtered p o) (filtered p u)
  filtered-join p (outcome xs a) (outcome ys q) = cong (λ zs → outcome zs (both a q)) (trans (cong (λ zs → each zs λ r → shown r ∷ []) (sift-++ p xs ys)) (each-++ (sift p xs) _))

  one-row : (p : Bool) (r : Row) → outcome (each (when p (r ∷ []) ++ []) λ r → shown r ∷ []) exhausted ≡ if-ok p (single (shown r))
  one-row true  r = refl
  one-row false r = refl

  -- A filter goes through the loops up to the single row.
  to-the-row : (p : Row → Bool) (s : Supply) (b t c fuel : Nat) (δ : Decisions) (K : Nat → Nat → Nat → Outcome (Nat × Nat))
             → ((x y z : Nat) → filtered p (single (x , y , z)) ≡ K x y z)
             → filtered p (row-search s b t c fuel δ) ≡ branches t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel K
  to-the-row p s b t c fuel δ K k = go fuel (rest δ (x-at s) b) _ _ λ x f → go f (rest δ (y-at s) x) _ _ λ y g → go g (rest δ (z-at s) c) _ _ λ z _ →
    trans (paid-through (filtered p) refl t (weight x y z) _) (cong (only-if t (weight x y z)) (k x y z))
    where go = walk-through (filtered p) (filtered-join p) refl

-- At every fuel and after any decisions, with order and status
guard-is-filter : (s : Supply) (b t c u v fuel : Nat) (δ : Decisions)
                → search fuel δ (except-at s b t c u v) ≡ filtered (on-xy (holds (not-both u v))) (row-search s b t c fuel δ)
guard-is-filter s b t c u v fuel δ = trans (except-searched s b t c u v fuel δ) (sym
  (to-the-row _ s b t c fuel δ _ λ x y z → trans (one-row _ (x , y , z)) (sym (guard-is u v x y _))))

-- `bundle` itself, and the same rows
bundle-is-shown : (s : Supply) (b t c fuel : Nat) (δ : Decisions) → search fuel δ (tree-at s b t c) ≡ filtered (λ _ → true) (row-search s b t c fuel δ)
bundle-is-shown s b t c fuel δ = trans (bundle-searched s b t c fuel δ) (sym (to-the-row _ s b t c fuel δ _ λ _ _ _ → refl))
