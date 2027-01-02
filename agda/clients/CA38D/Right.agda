{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, the caller as a whole, for all blocks, whatever hidden names they have, every sound ledger and safe limits:
--
-- * the number of the union is between the limits after any budgets in any number of turns, and the upper one is at most 2^j (`safe`, `low-enough`);
-- * from the first cap on, each turn is CA37R's own turn. A later cap changes nothing (`once-is-enough`). So CA37R's theorems hold as they are, and a caller
--   that begins with the cap may leave out the others;
-- * if the limits meet, a turn changes nothing at all (`stops`). So once the lower limit is 2^j, nothing more is paid (`full-stops`), and the number is 2^j;
-- * direct counting pays no more than its budgets (`no-more-than`), and it ends with the number if they are enough (`enough-ends`).
module CA38D.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; test-true)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; +-assoc ; +-comm)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; tuples ; power-of)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest)
open import CA30R.Spend using (Question)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA36E.Quads
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; state ; Stand ; ledger ; answers ; limits ; stand ; paid ; settled ; too-many ; lacks ; lacks₄ ; unless ; look-if ; read-into ; stand-of ; both-of ; module Turns)
open import CA36R.Right using (module For ; Good ; Says ; settled-is ; five-right) renaming (safe to safe-before)
open import CA37F.Anchor using (Found ; module Stops)
open import CA37R.Client using (module Resolve)
open import CA37R.Parts using (Count ; whole ; parts)
open import CA37R.PartsRight using (Inside ; all-need ; nothing-if-met)
import CA37R.Right as R
open import CA38D.Cap
open import CA38D.Client
open import CA38D.Universe

private variable
  n : Nat

------------------------------------------------------------------------
-- 1. Where the count stands, if the limits meet

-- Then the state stands at `settled`. A phase of direct counting has no stand.
Tidy : {j : Nat} → Phase j n → Set
Tidy (adding s)       = unless (meets (limits s)) (stand s) ≡ stand s
Tidy (counting _ _ _) = ⊤

private
  twice : (c : Bool) (r : Stand n) → unless c (unless c r) ≡ unless c r
  twice true  r = refl
  twice false r = refl

  still-settled : (c : Bool) → unless {n} c settled ≡ settled
  still-settled true  = refl
  still-settled false = refl

  below-self : (u : Nat) → (u ≤ᵇ u) ≡ true
  below-self u = test-true u u (≤-refl u)

capped-tidy : {j : Nat} (p : Phase j n) → Tidy (capped-phase p)
capped-tidy {j = j} (adding s) = twice (meets (capped j (limits s))) (stand s)
capped-tidy (counting _ _ _)   = tt

module _ {j n : Nat} (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) where
  private
    N = each tuples as
    module Before = Resolve which how as N
    module T = Turns how as N
    module S = Stops how as N (2 ∷ [])
    paid-directly = R.paid-directly which how as
    budgets       = R.budgets which how as
  open Capped which how as N

  private
    read-tidy : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) (vl : Verdict n × Nat) → Tidy {j = j} (adding (read-into t st k qs vl))
    read-tidy t st k qs (v , l) = twice (meets (closed-by v l k)) (stand-of v)

    look-tidy : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) (b : Bool) → Tidy {j = j} (adding (look-if N t st k qs b))
    look-tidy t st k qs true  = still-settled (meets k)
    look-tidy t st k qs false = read-tidy t st k qs (both-of N t st)

    threes-tidy : (b : Nat) (s : State n) → Tidy {j = j} (adding s) → Tidy {j = j} (adding (T.threes b s))
    threes-tidy zero    s                            h = h
    threes-tidy (suc b) (state t st k settled qs)      h = h
    threes-tidy (suc b) (state t st k (too-many f) qs) h = h
    threes-tidy (suc b) (state t st k (lacks q q′) qs) h = look-tidy _ st k _ (meets k)
    threes-tidy (suc b) (state t st k (lacks₄ f fs) qs) h = h

    fours-tidy : (b : Nat) (s : State n) → Tidy {j = j} (adding s) → Tidy {j = j} (adding (T.fours b s))
    fours-tidy zero    s                            h = h
    fours-tidy (suc b) (state t st k settled qs)      h = h
    fours-tidy (suc b) (state t st k (too-many f) qs) h = h
    fours-tidy (suc b) (state t st k (lacks q q′) qs) h = h
    fours-tidy (suc b) (state t st k (lacks₄ f fs) qs) h = look-tidy t _ k qs (meets k)

    change-tidy : (b : Nat) (s : State n) (f : Maybe (Found n)) (r : Stand n) → Tidy {j = j} (adding s) → Tidy (Before.directly b (Before.on-from s f r))
    change-tidy b s (just f) r            h = tt
    change-tidy b s nothing  (too-many _) h = tt
    change-tidy b s nothing  settled      h = h
    change-tidy b s nothing  (lacks _ _)  h = h
    change-tidy b s nothing  (lacks₄ _ _) h = h

  turn-tidy : (g : Budget) (p : Phase j n) → Tidy p → Tidy (Before.turn g p)
  turn-tidy g (adding s) h = change-tidy (for-direct g) (fst end) (snd end) (stand (fst end)) (fours-tidy (S.left-for (for-fours g) (snd end)) (T.threes (for-threes g) s) (threes-tidy (for-threes g) s h))
    where end = S.turn-unless (for-threes g , for-fours g) s
  turn-tidy g (counting _ _ _) h = tt

  ----------------------------------------------------------------------
  -- 2. Limits that meet end everything.

  private
    settled-stops : (g : Budget) (t : Ledger n) (st : Answers n) (k : Limits) (r : Stand n) (qs : List (Question n)) → r ≡ settled → Before.turn g (adding (state t st k r qs)) ≡ adding (state t st k r qs)
    settled-stops (budget zero    zero    d) t st k r qs refl = refl
    settled-stops (budget zero    (suc _) d) t st k r qs refl = refl
    settled-stops (budget (suc _) zero    d) t st k r qs refl = refl
    settled-stops (budget (suc _) (suc _) d) t st k r qs refl = refl

  met-stops : (g : Budget) (p : Phase j n) → Tidy p → meets (limits-now p) ≡ true → Before.turn g p ≡ p
  met-stops g (adding s)       h m = settled-stops g (ledger s) (answers s) (limits s) (stand s) (paid s) (trans (sym h) (cong (λ b → unless b (stand s)) m))
  met-stops g (counting s f c) h m = cong (counting s f) (nothing-if-met (for-direct g) c m)

  -- Then the whole turn is the cap, and that pays nothing.
  stops : (g : Budget) (p : Phase j n) → meets (capped j (limits-now p)) ≡ true → turn g p ≡ capped-phase p
  stops g p@(adding _)       m = met-stops g (capped-phase p) (capped-tidy p) m
  stops g p@(counting _ _ _) m = met-stops g (capped-phase p) (capped-tidy p) m

  cap-pays-nothing : (p : Phase j n) → paid-directly (capped-phase p) ≡ paid-directly p
  cap-pays-nothing (adding _)       = refl
  cap-pays-nothing (counting _ _ _) = refl

  ----------------------------------------------------------------------
  -- 3. Good phases, for the union of these blocks

  Low : Phase j n → Set
  Low p = highest (limits-now p) ≤ power-of j

  capped-low : (p : Phase j n) → Low (capped-phase p)
  capped-low (adding s)       = snd (no-higher j (highest (limits s)))
  capped-low (counting _ _ c) = snd (no-higher j (highest (whole c)))

  -- A cap that is kept already changes nothing.
  unchanged : (p : Phase j n) → Low p → Tidy p → capped-phase p ≡ p
  unchanged (adding s) l h = trans
    (cong (λ u → with-limits (from-to (lowest (limits s)) u)) (as-it-was j (highest (limits s)) l))
    (cong (λ r → adding (state (ledger s) (answers s) (limits s) r (paid s))) h)
    where
    with-limits : Limits → Phase j n
    with-limits k = adding (state (ledger s) (answers s) k (unless (meets k) (stand s)) (paid s))
  unchanged (counting s f c) l h = cong (λ u → counting s f (record { whole = from-to (lowest (whole c)) u ; parts = parts c })) (as-it-was j (highest (whole c)) l)

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      fits : size us ≤ power-of j
      fits = union-fits as us U

    capped-good : (p : Phase j n) → R.Good-phase which how as us U p → R.Good-phase which how as us U (capped-phase p)
    capped-good (adding s) h = record
      { sound = Good.sound h ; sound₄ = Good.sound₄ h ; inside = capped-safe {j} (limits s) (size us) fits (Good.inside h) ; holds = says (meets k) refl (stand s) (Good.holds h) }
      where
      k = capped j (limits s)
      -- A count that is settled has limits that meet, and the cap is no wider.
      still : meets (limits s) ≡ true → meets k ≡ true
      still m = test-true (highest k) (lowest k) (≤-trans (highest k) (highest (limits s)) (lowest k) (fst (no-higher j (highest (limits s)))) (is-below (highest (limits s)) (lowest k) m))
        where
        is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
        is-below zero    b       _ = tt
        is-below (suc a) zero    ()
        is-below (suc a) (suc b) e = is-below a b e
      says : (b : Bool) → meets k ≡ b → (r : Stand n) → Says as (limits s) r → Says as k (unless b r)
      says true  e r            _ = e
      says false e settled      m = still m
      says false e (too-many _) a = a
      says false e (lacks _ _)  _ = tt
      says false e (lacks₄ _ _) _ = tt
    capped-good (counting s f c) (h , (i , w)) = h , (capped-safe {j} (whole c) (size us) fits i , w)

    good-turn : (g : Budget) (p : Phase j n) → R.Good-phase which how as us U p → R.Good-phase which how as us U (turn g p)
    good-turn g p h = R.turn-good which how as us U g (capped-phase p) (capped-good p h)

    good-turns : (gs : List Budget) (p : Phase j n) → R.Good-phase which how as us U p → R.Good-phase which how as us U (turns gs p)
    good-turns []       p h = h
    good-turns (g ∷ gs) p h = good-turns gs (turn g p) (good-turn g p h)

    private
      low-turn : (g : Budget) (p : Phase j n) → R.Good-phase which how as us U p → Low p → Low (Before.turn g p)
      low-turn g p h l = ≤-trans (highest (limits-now (Before.turn g p))) (highest (limits-now p)) (power-of j) (snd (R.within which how as us U (g ∷ []) p h)) l

    -- After one cap there is nothing left for another one to do.
    once-is-enough : (gs : List Budget) (p : Phase j n) → R.Good-phase which how as us U p → Low p → Tidy p → turns gs p ≡ Before.turns gs p
    once-is-enough []       p h l r = refl
    once-is-enough (g ∷ gs) p h l r = trans (cong (λ q → turns gs (Before.turn g q)) (unchanged p l r))
      (once-is-enough gs (Before.turn g p) (R.turn-good which how as us U g p h) (low-turn g p h l) (turn-tidy g p r))

    -- So a caller that takes over a phase without the cap may cut the limits once, and then go on with CA37R's turns.
    taken-over : (g : Budget) (gs : List Budget) (p : Phase j n) → R.Good-phase which how as us U p → turns (g ∷ gs) p ≡ Before.turns (g ∷ gs) (capped-phase p)
    taken-over g gs p h = once-is-enough gs (turn g p) (good-turn g p h) (low-turn g (capped-phase p) (capped-good p h) (capped-low p)) (turn-tidy g (capped-phase p) (capped-tidy p))

    low-enough : (g : Budget) (p : Phase j n) → R.Good-phase which how as us U p → (lowest (limits-now (turn g p)) ≤ size us) × ((size us ≤ highest (limits-now (turn g p))) × (highest (limits-now (turn g p)) ≤ power-of j))
    low-enough g p h = fst i , snd i , low-turn g (capped-phase p) (capped-good p h) (capped-low p)
      where i = R.inside-now which how as us U (turn g p) (good-turn g p h)

    -- The lower limit is 2^j: nothing is paid, and that is the number.
    full-stops : (g : Budget) (p : Phase j n) → R.Good-phase which how as us U p → power-of j ≤ lowest (limits-now p) → (turn g p ≡ capped-phase p) × (size us ≡ power-of j)
    full-stops g p h l = stops g p (fst met) , snd met
      where met = full {j} (limits-now p) (size us) fits (R.inside-now which how as us U p h) l

    -- With a direct budget for the open regions, one turn gives the number.
    enough-ends : (g : Budget) (s : State n) (f : Maybe (Found n)) (c : Count j) → R.Good-phase which how as us U (counting s f c) → all-need (parts c) ≤ for-direct g →
                  (lowest (limits-now (turn g (counting s f c))) ≡ size us) × (highest (limits-now (turn g (counting s f c))) ≡ size us)
    enough-ends g s f c h m = R.enough-ends which how as us U g s f (capped-count c) (capped-good (counting s f c) h) m

    --------------------------------------------------------------------
    -- 4. From a sound ledger and safe limits

    module _ (t : Ledger n) (s : For.T.Sound j as t) (k : Limits) (i : Inside k (size us)) (ps : List (Question n)) where
      private
        k′    = capped j k
        start = Before.begin t k ps
        first = T.begin t k′ ps
        i′ : Inside k′ (size us)
        i′ = capped-safe {j} k (size us) fits i

      -- CA37R says this of its own beginning, but keeps it to itself.
      begins-good : R.Good-phase which how as us U (begin t k ps)
      begins-good = record { sound = kept (meets k′) ; sound₄ = none-yet (meets k′) ; inside = safe-before how as us U t s k′ i′ ps [] ; holds = says (stand first) refl }
        where
        kept : (c : Bool) → For.T.Sound j as (ledger (look-if N t [] k′ ps c))
        kept true  = s
        kept false = s
        none-yet : (c : Bool) → For.F.Sound₄ j as (answers (look-if N t [] k′ ps c))
        none-yet true  = tt
        none-yet false = tt
        says : (r : Stand n) → stand first ≡ r → Says as (limits first) (stand first)
        says settled      e = subst (Says as (limits first)) (sym e) (subst (λ l → (highest (limits first) ≤ᵇ l) ≡ true) (sym (fst both)) (subst (λ h → (h ≤ᵇ size us) ≡ true) (sym (snd both)) (below-self (size us))))
          where both = settled-is how as us U t s k′ i′ ps [] e
        says (too-many f) e = subst (Says as (limits first)) (sym e) (five-right how as us U t s k′ i′ ps [] f e)
        says (lacks _ _)  e = subst (Says as (limits first)) (sym e) tt
        says (lacks₄ _ _) e = subst (Says as (limits first)) (sym e) tt

      safe : (gs : List Budget) → Inside (limits-now (turns gs (begin t k ps))) (size us)
      safe gs = R.inside-now which how as us U _ (good-turns gs (begin t k ps) begins-good)

  ----------------------------------------------------------------------
  -- 5. What direct counting pays, for any ledger

  no-more-than : (gs : List Budget) (p : Phase j n) → paid-directly (turns gs p) ≤ budgets gs + paid-directly p
  no-more-than []       p = ≤-refl (paid-directly p)
  no-more-than (g ∷ gs) p = ≤-trans (paid-directly (turns gs (turn g p))) (budgets gs + paid-directly (turn g p)) ((for-direct g + budgets gs) + paid-directly p) (no-more-than gs (turn g p))
    (subst (budgets gs + paid-directly (turn g p) ≤_) moved (≤-plus (budgets gs) (budgets gs) (paid-directly (turn g p)) (for-direct g + paid-directly p) (≤-refl (budgets gs)) one))
    where
    one : paid-directly (turn g p) ≤ for-direct g + paid-directly p
    one = subst (λ q → paid-directly (turn g p) ≤ for-direct g + q) (cap-pays-nothing p) (R.turn-pays which how as g (capped-phase p))
    moved : budgets gs + (for-direct g + paid-directly p) ≡ (for-direct g + budgets gs) + paid-directly p
    moved = trans (sym (+-assoc (budgets gs) (for-direct g) (paid-directly p))) (cong (_+ paid-directly p) (+-comm (budgets gs) (for-direct g)))
