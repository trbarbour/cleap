{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29J, the theorems. A decisive verdict is right about the final number, and no more looking
-- changes it, in any order. Units that are given in two parts give the reply that they give
-- together. No unit is spent after a decision, and none is lost. With one unit for each split that
-- some row reaches there is always a decision.
module CA29J.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (Decisions ; status ; search ; _≤_)
open import CA14C.Program using (Keys)
open import CA14C.Project using (size)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Partition using (Asks-only ; covers)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most ; exactly)
open import CA23F.Numbers
open import CA23F.Sound using (Inside)
open import CA23F.Truth using (final ; by-blocks-final)
open import CA25D.Direct using (starts)
open import CA25D.Exact using (search-state)
open import CA28F.Inspect
open import CA28F.Exact hiding (account-of ; same-status)
open import CA29J.Ask

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Machine comparison and order

private
  less : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  less a       zero    ()
  less zero    (suc b) e = tt
  less (suc a) (suc b) e = less a b e

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less zero    (suc b) ()
  not-less (suc a) (suc b) e = not-less a b e

  is-less : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  is-less zero    (suc b) h = refl
  is-less (suc a) (suc b) h = is-less a b h

  isn't-less : (a b : Nat) → b ≤ a → (a < b) ≡ false
  isn't-less a       zero    h = refl
  isn't-less (suc a) (suc b) h = isn't-less a b h

------------------------------------------------------------------------
-- 2. What a verdict claims of the number n

Claims : Nat → Nat → Verdict → Set
Claims t n reached     = t ≤ n
Claims t n missed      = suc n ≤ t
Claims t n (between b) = Inside (exactly n) b × ((suc (least b) ≤ t) × (t ≤ most b))

Decisive : Verdict → Set
Decisive reached     = ⊤
Decisive missed      = ⊤
Decisive (between _) = ⊥

judged-right : (t n : Nat) (b : Bounds) → Inside (exactly n) b → Claims t n (verdict t b)
judged-right t n (a to b) (p , q) = by (a < t) (b < t) refl refl
  where
  by : (low high : Bool) → (a < t) ≡ low → (b < t) ≡ high → Claims t n (judge low high (a to b))
  by false _     e u = ≤-trans t a n (not-less a t e) p
  by true  true  e u = ≤-trans (suc n) (suc b) t q (less b t u)
  by true  false e u = (p , q) , less a t e , not-less b t u

-- Narrower bounds around some number keep a decisive verdict.
kept : (t n : Nat) (b c : Bounds) → Inside (exactly n) c → Inside c b → Decisive (verdict t b) → verdict t c ≡ verdict t b
kept t n (a to b) (a′ to b′) (r , s) (p , q) = by (a < t) (b < t) refl refl
  where
  by : (low high : Bool) → (a < t) ≡ low → (b < t) ≡ high → Decisive (judge low high (a to b)) → verdict t (a′ to b′) ≡ judge low high (a to b)
  by false _     e u _ = cong (λ low → judge low (b′ < t) (a′ to b′)) (isn't-less a′ t (≤-trans t a a′ (not-less a t e) p))
  by true  false e u ()
  by true  true  e u _ = trans (cong (λ low → judge low (b′ < t) (a′ to b′)) (is-less a′ t (≤-trans (suc a′) (suc b′) t (≤-trans a′ n b′ r s) b′<t)))
    (cong (λ high → judge true high (a′ to b′)) (is-less b′ t b′<t))
    where
    b′<t : suc b′ ≤ t
    b′<t = ≤-trans (suc b′) (suc b) t q (less b t u)

-- One number is always decisive.
settled : (t n : Nat) → Decisive (verdict t (exactly n))
settled t n = by (n < t)
  where
  by : (l : Bool) → Decisive (judge l l (exactly n))
  by true  = tt
  by false = tt

------------------------------------------------------------------------
-- 3. The pieces of a reply are CA28F's, after the units that were used. Before that, no bounds were
-- decisive.

Open : Verdict → Set
Open reached     = ⊥
Open missed      = ⊥
Open (between _) = ⊤

not-both : (v : Verdict) → Open v → Decisive v → ⊥
not-both reached     () _
not-both missed      () _
not-both (between _) _ ()

module _ (m : Nat) (ws : Keys m) (o : Order) (t : Nat) where

  -- What `ask` does with one more unit
  one-step : (k : Nat) (xs : List (Piece A)) (b : Bounds) (v : Nat) (vs : List Nat) → verdict t (total xs) ≡ between b → widths xs ≡ v ∷ vs
           → ask m ws o t (suc k) xs ≡ ask m ws o t k (open-at m ws (there (o (v ∷ vs)) (v ∷ vs)) xs)
  one-step k xs b v vs e w = trans (cong (λ u → ask-if m ws o t u (suc k) xs) e) (cong (λ us → ask-at m ws o t b k us xs) w)

  record Traced (k : Nat) (xs : List (Piece A)) (r : Reply A) : Set where
    field
      used     : Nat
      adds-up  : used + credit r ≡ k
      pieces-are : state r ≡ after m ws o used xs
      verdict-is : says r ≡ verdict t (total (state r))
      no-sooner  : (i : Nat) → suc i ≤ used → Open (verdict t (total (after m ws o i xs)))
      stops    : Open (says r) → (credit r ≡ 0) ⊎ (widths (state r) ≡ [])

  traced : (k : Nat) (xs : List (Piece A)) → Traced k xs (ask m ws o t k xs)
  traced k xs = by (verdict t (total xs)) refl k
    where
    here : (k : Nat) (v : Verdict) → v ≡ verdict t (total xs) → (Open v → (k ≡ 0) ⊎ (widths xs ≡ [])) → Traced k xs (reply v k xs)
    here k v e s = record { used = 0 ; adds-up = refl ; pieces-are = refl ; verdict-is = e ; no-sooner = λ _ () ; stops = s }
    by : (v : Verdict) → v ≡ verdict t (total xs) → (k : Nat) → Traced k xs (ask-if m ws o t v k xs)
    by reached     e k       = here k reached e λ ()
    by missed      e k       = here k missed e λ ()
    by (between b) e zero    = here 0 (between b) e λ _ → inl refl
    by (between b) e (suc k) = with-widths (widths xs) refl
      where
      with-widths : (vs : List Nat) → widths xs ≡ vs → Traced (suc k) xs (ask-at m ws o t b k vs xs)
      with-widths []       w = here (suc k) (between b) e λ _ → inr w
      with-widths (v ∷ vs) w = record
        { used       = suc (used rest)
        ; adds-up    = cong suc (adds-up rest)
        ; pieces-are = trans (pieces-are rest) (sym (opens (used rest)))
        ; verdict-is = verdict-is rest
        ; no-sooner  = λ { zero h → subst Open e tt ; (suc i) h → subst (λ ys → Open (verdict t (total ys))) (sym (opens i)) (no-sooner rest i h) }
        ; stops      = stops rest }
        where
        open Traced
        ys = open-at m ws (there (o (v ∷ vs)) (v ∷ vs)) xs
        rest = traced k ys
        opens : (i : Nat) → after m ws o (suc i) xs ≡ after m ws o i ys
        opens i = cong (λ us → fst (lookedC m ws o i us xs)) w

------------------------------------------------------------------------
-- 4. Units in two parts, with the same order and target. The second part goes on with what the first
-- one left, and the reply is the one for all units together: verdict, units left and pieces.

  resumed : (j k : Nat) (xs : List (Piece A)) → go-on m ws o t k (ask m ws o t j xs) ≡ ask m ws o t (j + k) xs
  resumed j k xs = by (verdict t (total xs)) refl j
    where
    by : (v : Verdict) → verdict t (total xs) ≡ v → (j : Nat) → go-on m ws o t k (ask-if m ws o t v j xs) ≡ ask m ws o t (j + k) xs
    by reached     e j       = refl
    by missed      e j       = refl
    by (between b) e zero    = refl
    by (between b) e (suc j) = with-widths (widths xs) refl
      where
      with-widths : (vs : List Nat) → widths xs ≡ vs → go-on m ws o t k (ask-at m ws o t b j vs xs) ≡ ask m ws o t (suc j + k) xs
      with-widths []       w = refl
      with-widths (v ∷ vs) w = trans (resumed j k (open-at m ws (there (o (v ∷ vs)) (v ∷ vs)) xs)) (sym (one-step (j + k) xs b v vs e w))

  -- A question that is decided at once uses no unit.
  at-once : (k : Nat) (xs : List (Piece A)) → Decisive (verdict t (total xs)) → ask m ws o t k xs ≡ reply (verdict t (total xs)) k xs
  at-once k xs = by (verdict t (total xs))
    where
    by : (v : Verdict) → Decisive v → ask-if m ws o t v k xs ≡ reply v k xs
    by reached     d = refl
    by missed      d = refl
    by (between _) ()

------------------------------------------------------------------------
-- 5. The work: each unit that is used makes one piece more. A piece is a counted block, with one start
-- of the solver, or a closed split.

  private
    chosen : (j v : Nat) (vs : List Nat) → is-there (there j (v ∷ vs)) (v ∷ vs) ≡ true
    chosen j v vs = go (is-there j (v ∷ vs)) refl
      where
      go : (b : Bool) → is-there j (v ∷ vs) ≡ b → is-there (or-first b j) (v ∷ vs) ≡ true
      go true  e = e
      go false e = refl

  work : (k : Nat) (xs : List (Piece A)) → size (state (ask m ws o t k xs)) + credit (ask m ws o t k xs) ≡ size xs + k
  work k xs = by (verdict t (total xs)) k
    where
    by : (v : Verdict) (k : Nat) → size (state (ask-if m ws o t v k xs)) + credit (ask-if m ws o t v k xs) ≡ size xs + k
    by reached     k       = refl
    by missed      k       = refl
    by (between b) zero    = refl
    by (between b) (suc k) = with-widths (widths xs) refl
      where
      with-widths : (vs : List Nat) → widths xs ≡ vs → size (state (ask-at m ws o t b k vs xs)) + credit (ask-at m ws o t b k vs xs) ≡ size xs + suc k
      with-widths []       w = refl
      with-widths (v ∷ vs) w = trans (work k (open-at m ws j xs)) (trans (plus (snd (open-one m ws j xs (trans (cong (is-there j) w) (chosen (o (v ∷ vs)) v vs)))) refl) (sym (+-suc (size xs) k)))
        where j = there (o (v ∷ vs)) (v ∷ vs)

------------------------------------------------------------------------
-- 6. What a caller has

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (asks : Asks-only m ws δ p) (o : Order) (t : Nat) where

  private
    start : (f : Nat) → List (Piece A)
    start f = pieces m ws f δ p

    answer : (k f : Nat) → Reply A
    answer k f = asked m ws o t k f δ p

    used-up : (k f : Nat) → Nat
    used-up k f = Traced.used (traced m ws o t k (start f))

    -- The bounds of the reply are CA28F's, for the units that were used.
    bounds-are : (k f : Nat) → total (state (answer k f)) ≡ interval m ws o (used-up k f) f δ p
    bounds-are k f = cong total (Traced.pieces-are (traced m ws o t k (start f)))

    around : (k f : Nat) → Inside (exactly (final m ws δ p)) (total (state (answer k f)))
    around k f = subst (Inside (exactly (final m ws δ p))) (sym (bounds-are k f)) (sound m ws δ p asks o (used-up k f) f)

    fits : (k f : Nat) → Fit m ws (state (answer k f))
    fits k f = subst (Fit m ws) (sym (Traced.pieces-are (traced m ws o t k (start f)))) (looks-fit m ws o (used-up k f) (start f) (fit-first m ws f δ p (covers m ws δ p asks)))

    same-truth : (k f : Nat) → truth m ws (state (answer k f)) ≡ final m ws δ p
    same-truth k f = trans (cong (truth m ws) (Traced.pieces-are (traced m ws o t k (start f)))) (trans (looks-truth m ws o (used-up k f) (start f)) (trans (truth-first m ws f δ p) (sym (by-blocks-final m ws δ p asks))))

  -- THE VERDICT IS RIGHT. If there is none, the bounds hold the final number and the target.
  right : (k f : Nat) → Claims t (final m ws δ p) (says (answer k f))
  right k f = subst (Claims t (final m ws δ p)) (sym (Traced.verdict-is (traced m ws o t k (start f)))) (judged-right t (final m ws δ p) (total (state (answer k f))) (around k f))

  -- A DECISIVE VERDICT STAYS, for any number of further units in any order.
  stable : (k f : Nat) → Decisive (says (answer k f)) → (o′ : Order) (g : Nat) → verdict t (total (after m ws o′ g (state (answer k f)))) ≡ says (answer k f)
  stable k f d o′ g = trans (kept t (final m ws δ p) (total s) (total (after m ws o′ g s)) around-later (looks-inside m ws o′ g s (fits k f)) (subst Decisive is d)) (sym is)
    where
    s = state (answer k f)
    is = Traced.verdict-is (traced m ws o t k (start f))
    N = still-to-open s
    -- Enough units give the final number, which is still there.
    around-later : Inside (exactly (final m ws δ p)) (total (after m ws o′ g s))
    around-later = subst (λ b → Inside b (total (after m ws o′ g s))) at-end
      (subst (λ ys → Inside (total ys) (total (after m ws o′ g s))) (sym (looks-on m ws o′ g N s)) (looks-inside m ws o′ N (after m ws o′ g s) (looks-fit m ws o′ g s (fits k f))))
      where
      at-end : total (after m ws o′ (g + N) s) ≡ exactly (final m ws δ p)
      at-end = trans (all-open m ws _ (looks-all m ws o′ (g + N) s (subst (N ≤_) (+-comm N g) (≤-more N g)))) (cong exactly (trans (looks-truth m ws o′ (g + N) s) (same-truth k f)))

  -- So a further question costs nothing, and gives the same reply with all units.
  no-more-work : (k f : Nat) → Decisive (says (answer k f)) → (o′ : Order) (g : Nat) → ask m ws o′ t g (state (answer k f)) ≡ reply (says (answer k f)) g (state (answer k f))
  no-more-work k f d o′ g = trans (at-once m ws o′ t g (state (answer k f)) (subst Decisive is d)) (cong (λ v → reply v g (state (answer k f))) (sym is))
    where is = Traced.verdict-is (traced m ws o t k (start f))

  -- Two allowances are one.
  two-parts : (j k f : Nat) → go-on m ws o t k (answer j f) ≡ answer (j + k) f
  two-parts j k f = resumed m ws o t j k (start f)

  -- With a unit for each split that some row reaches there is a verdict.
  always : (k f : Nat) → to-open δ p ≤ k → Decisive (says (answer k f))
  always k f h = by (says (answer k f)) refl
    where
    T = traced m ws o t k (start f)
    is = Traced.verdict-is T
    one-number : widths (state (answer k f)) ≡ [] → Decisive (says (answer k f))
    one-number w = subst Decisive (sym (trans is (cong (verdict t) (all-open m ws (state (answer k f)) w)))) (settled t _)
    by : (v : Verdict) → says (answer k f) ≡ v → Decisive v
    by reached     e = tt
    by missed      e = tt
    by (between b) e = subst Decisive e (one-number (nothing-closed (Traced.stops T (subst Open (sym e) tt))))
      where
      nothing-closed : (credit (answer k f) ≡ 0) ⊎ (widths (state (answer k f)) ≡ []) → widths (state (answer k f)) ≡ []
      nothing-closed (inr w) = w
      nothing-closed (inl c) = trans (cong widths (Traced.pieces-are T)) (looks-all m ws o (Traced.used T) (start f)
        (subst (still-to-open (start f) ≤_) (sym all) (≤-trans (still-to-open (start f)) (to-open δ p) k (still-less m ws f δ p) h)))
        where
        all : Traced.used T ≡ k
        all = trans (sym (+-zero _)) (trans (cong (Traced.used T +_) (sym c)) (Traced.adds-up T))

  -- If there is none, all units are used, and the bounds are CA28F's for them.
  undecided : (k f : Nat) → Open (says (answer k f)) → (credit (answer k f) ≡ 0) × (total (state (answer k f)) ≡ interval m ws o k f δ p)
  undecided k f u = by (Traced.stops T u)
    where
    T = traced m ws o t k (start f)
    r = answer k f
    by : (credit r ≡ 0) ⊎ (widths (state r) ≡ []) → (credit r ≡ 0) × (total (state r) ≡ interval m ws o k f δ p)
    by (inl c) = c , trans (bounds-are k f) (cong (λ j → interval m ws o j f δ p) (trans (sym (+-zero _)) (trans (cong (Traced.used T +_) (sym c)) (Traced.adds-up T))))
    by (inr w) = ⊥-elim (not-both (says r) u (subst Decisive (sym (trans (Traced.verdict-is T) (cong (verdict t) (all-open m ws (state r) w)))) (settled t _)))

  -- Starts of the solver, closed splits and the units that are left
  account-of : (k f : Nat) → (solves (state (answer k f)) + size (widths (state (answer k f)))) + credit (answer k f) ≡ (starts f δ p + size (widths (start f))) + k
  account-of k f = trans (plus (each-piece m ws (state (answer k f))) refl) (trans (work m ws o t k (start f)) (plus (trans (sym (each-piece m ws (start f))) (plus (solves-first m ws f δ p) refl)) refl))

  -- The status isn't touched by a verdict.
  same-status : (f : Nat) → search-says f δ p ≡ status (search f δ (tree p))
  same-status f = search-state m ws f δ p

-- No row is asked for: decided at once, whatever the plan.
none-wanted : (m : Nat) (ws : Keys m) (o : Order) (k : Nat) (xs : List (Piece A)) → ask m ws o 0 k xs ≡ reply reached k xs
none-wanted m ws o k xs = trans (at-once m ws o 0 k xs (subst Decisive (sym (zero-target (total xs))) tt)) (cong (λ v → reply v k xs) (zero-target (total xs)))
  where
  zero-target : (b : Bounds) → verdict 0 b ≡ reached
  zero-target (a to b) = refl
