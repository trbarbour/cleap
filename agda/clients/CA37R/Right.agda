{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, the client as a whole, for all blocks, every sound ledger and safe limits. After any budgets, in any number of turns:
--
-- * the number of the union is between the limits (`safe`), and they are never wider than before (`within`);
-- * the excess that goes into the lower limit is certified: the five differ, and really share so many tuples (`excess-safe`);
-- * if five are found, no four is paid in this turn (`no-four-then`), and after the change to direct counting none is ever paid, nor a pair or a
--   triple (`stays`): what the sum was worth is kept as it is;
-- * if the direct budget is enough for the open regions, both limits are the number (`enough-ends`). `change-needs` says what is enough at the
--   change, and `no-more-than` that direct counting never pays more than its budgets.
--
-- Five that are only named by CA36E's verdict (`too-many`) change nothing in the limits (`named-adds-nothing`).
module CA37R.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Val ; Var)
open import CA15C.Finite using (size ; val-discrete)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; +-assoc ; +-comm)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA30R.Spend using (Question)
open import CA32D.Many using (Choice)
open import CA35D.Right using (All-in)
open import CA36D.Regions using (regions)
open import CA36E.Quads
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; Stand ; ledger ; answers ; limits ; stand ; settled ; too-many ; lacks ; lacks₄ ; look-if ; module Turns)
open import CA36R.Right using (module For ; Good ; Says ; turns-good ; turns-within ; settled-is ; five-right) renaming (safe to safe-before)
open import CA31E.Resume using (meets)
open import CA37E.Blocks using (singles ; triples ; pairs ; fours)
open import CA37F.Anchor using (Found ; shares ; five-members ; module Stops)
open import CA37F.Right using (Differ ; list-of ; five-is-right ; module Of)
open import CA37R.Parts using (Count ; whole ; parts ; begun ; direct ; paid-in-all)
open import CA37R.PartsRight using (Inside ; Good-count ; begun-good ; direct-good ; direct-ends ; direct-within ; all-need ; in-regions ; needed-at-first ; not-more ; begun-within ; nothing-at-first)
open import CA37R.Excess using (module Certified)
open import CA37R.Client

private variable
  n : Nat

private
  is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-below zero    b       _ = tt
  is-below (suc a) zero    ()
  is-below (suc a) (suc b) e = is-below a b e

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → choose c b a ≤ z
    by true  = q
    by false = p

  more-low : (a b : Nat) → a ≤ larger a b
  more-low a b = by (a ≤ᵇ b) refl
    where
    by : (c : Bool) → (a ≤ᵇ b) ≡ c → a ≤ choose c b a
    by true  e = is-below a b e
    by false _ = ≤-refl a

  itself : (u : Nat) → (u ≤ᵇ u) ≡ true
  itself zero    = refl
  itself (suc u) = itself u

  more-below : {a b : Nat} (c : Nat) → a ≤ b → c + a ≤ c + b
  more-below {a} {b} c l = ≤-plus c c a b (≤-refl c) l

module _ {j n : Nat} (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) where
  private
    N = each tuples as
    module C = Certified (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
  open Resolve which how as N
  open Stops how as N (2 ∷ []) using (turn-unless ; left-for)

  ----------------------------------------------------------------------
  -- 1. What is kept, by definition

  -- If five are found, this is a turn of CA36R's with no budget for fours.
  no-four-then : (b b₄ : Nat) (s : State n) (f : Found n) → snd (turn-unless (b , b₄) s) ≡ just f → fst (turn-unless (b , b₄) s) ≡ Turns.turn how as N (b , 0) s
  no-four-then b b₄ s f e = cong (λ f → Turns.turn how as N (b , left-for b₄ f) s) e

  -- While counting directly, the ledger and the answers for fours stay as they are, whatever budgets are left for them.
  stays : (g : Budget) (s : State n) (f : Maybe (Found n)) (c : Count j) → turn g (counting s f c) ≡ counting s f (direct (for-direct g) c)
  stays g s f c = refl

  -- Five that are only named change nothing in the limits with which direct counting begins.
  named-adds-nothing : (s : State n) (f : Five n) → on-from s nothing (too-many f) ≡ counting s nothing (begun which as N (ledger s) (limits s))
  named-adds-nothing s f = refl

  -- What direct counting has paid so far
  paid-directly : Phase j n → Nat
  paid-directly (adding _)       = 0
  paid-directly (counting _ _ c) = paid-in-all (parts c)

  budgets : List Budget → Nat
  budgets []       = 0
  budgets (g ∷ gs) = for-direct g + budgets gs

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    open For j using (module T ; module F)

    --------------------------------------------------------------------
    -- 2. Good phases

    Good-phase : Phase j n → Set
    Good-phase (adding s)       = Good how as us U s
    Good-phase (counting s f c) = Σ (Good how as us U s) λ h → Good-count which as (ledger s) (Good.sound h) us U c

    private
      -- What the members of five show together
      shared-by-all : (f : Five n) (v : Val j) → Shows (Of.five-as-one j as f) v → All-in (λ i → Shows (at as i) v) (list-of f)
      shared-by-all (five a b c e o) v h =
        let q , s₅ = fst (joint-exact _ _ v) h ; r , s₄ = fst (joint-exact _ _ v) q ; t , s₃ = fst (joint-exact _ _ v) r ; s₁ , s₂ = fst (joint-exact _ _ v) t in s₁ , s₂ , s₃ , s₄ , s₅ , tt

      long : (f : Five n) → size (list-of f) ≡ 5
      long (five _ _ _ _ _) = refl

    -- The excess is certified.
    excess-safe : (s : State n) → Good how as us U s → (f : Found n) → (shares f ≤ tuples (Of.five-as-one j as (five-members f))) × Differ (list-of (five-members f)) →
                  at-least-with (shares f) N (ledger s) (answers s) ≤ size us
    excess-safe s h f (many , d) = C.with-excess-right as (answers s) (Good.sound₄ h) (ledger s) (Good.sound h) us U (shares f)
      (≤-trans (few + shares f) (few + tuples five-one) ((size us + pairs as) + fours as) (more-below few many)
        (C.five-below as us U five-one (list-of (five-members f)) (long (five-members f)) d (shared-by-all (five-members f))))
      where
      five-one = Of.five-as-one j as (five-members f)
      few = singles as + triples as

    private
      change-good : (s : State n) (f : Maybe (Found n)) (k : Limits) → Good how as us U s → Inside k (size us) → Good-phase (change s f k)
      change-good s f k h i = h , begun-good which as (ledger s) (Good.sound h) us U k i

      directly-good : (b : Nat) (p : Phase j n) → Good-phase p → Good-phase (directly b p)
      directly-good b (adding s)       h       = h
      directly-good b (counting s f c) (h , k) = h , direct-good which as (ledger s) (Good.sound h) us U b c k

      on-from-good : (s : State n) (f : Maybe (Found n)) (r : Stand n) → Good how as us U s →
                     ((g : Found n) → f ≡ just g → (shares g ≤ tuples (Of.five-as-one j as (five-members g))) × Differ (list-of (five-members g))) → Good-phase (on-from s f r)
      on-from-good s (just f) r            h w = change-good s (just f) _ h
        (larger-least (lowest (limits s)) _ (size us) (fst (Good.inside h)) (excess-safe s h f (w f refl)) , snd (Good.inside h))
      on-from-good s nothing  (too-many _) h _ = change-good s nothing (limits s) h (Good.inside h)
      on-from-good s nothing  settled      h _ = h
      on-from-good s nothing  (lacks _ _)  h _ = h
      on-from-good s nothing  (lacks₄ _ _) h _ = h

      state-good : (g : Budget) (s : State n) → Good how as us U s → Good how as us U (fst (turn-unless (for-threes g , for-fours g) s))
      state-good g s h = turns-good how as us U ((for-threes g , left-for (for-fours g) (snd (turn-unless (for-threes g , for-fours g) s))) ∷ []) s h

    turn-good : (g : Budget) (p : Phase j n) → Good-phase p → Good-phase (turn g p)
    turn-good g (adding s) h = directly-good (for-direct g) (on-from s′ f (stand s′))
        (on-from-good s′ f (stand s′) (state-good g s h) (five-is-right how as (2 ∷ []) us U (for-threes g) (for-fours g) s h))
      where
      s′ = fst (turn-unless (for-threes g , for-fours g) s)
      f  = snd (turn-unless (for-threes g , for-fours g) s)
    turn-good g p@(counting _ _ _) h = directly-good (for-direct g) p h

    turns-are-good : (gs : List Budget) (p : Phase j n) → Good-phase p → Good-phase (turns gs p)
    turns-are-good []       p h = h
    turns-are-good (g ∷ gs) p h = turns-are-good gs (turn g p) (turn-good g p h)

    inside-now : (p : Phase j n) → Good-phase p → Inside (limits-now p) (size us)
    inside-now (adding s)       h       = Good.inside h
    inside-now (counting s f c) (_ , k) = fst k

    --------------------------------------------------------------------
    -- 3. Limits

    Narrower : Phase j n → Phase j n → Set
    Narrower p p′ = (lowest (limits-now p) ≤ lowest (limits-now p′)) × (highest (limits-now p′) ≤ highest (limits-now p))

    private
      same : (k : Limits) → (lowest k ≤ lowest k) × (highest k ≤ highest k)
      same k = ≤-refl (lowest k) , ≤-refl (highest k)

      onward : (k l m : Limits) → (lowest k ≤ lowest l) × (highest l ≤ highest k) → (lowest l ≤ lowest m) × (highest m ≤ highest l) → (lowest k ≤ lowest m) × (highest m ≤ highest k)
      onward k l m (a , b) (c , e) = ≤-trans (lowest k) (lowest l) (lowest m) a c , ≤-trans (highest m) (highest l) (highest k) e b

      directly-within : (b : Nat) (p : Phase j n) → Narrower p (directly b p)
      directly-within b (adding s)       = same (limits s)
      directly-within b (counting s f c) = direct-within b c

      change-within : (s : State n) (k : Limits) → (lowest k ≤ lowest (whole (begun which as N (ledger s) k))) × (highest (whole (begun which as N (ledger s) k)) ≤ highest k)
      change-within s k = begun-within which as N (ledger s) k

      on-from-within : (s : State n) (f : Maybe (Found n)) (r : Stand n) → Narrower (adding s) (on-from s f r)
      on-from-within s (just f) r            = onward (limits s) (with-excess N s f) (whole (begun which as N (ledger s) (with-excess N s f))) (more-low (lowest (limits s)) (at-least-with (shares f) N (ledger s) (answers s)) , ≤-refl (highest (limits s))) (change-within s (with-excess N s f))
      on-from-within s nothing  (too-many _) = change-within s (limits s)
      on-from-within s nothing  settled      = same (limits s)
      on-from-within s nothing  (lacks _ _)  = same (limits s)
      on-from-within s nothing  (lacks₄ _ _) = same (limits s)

      turn-within : (g : Budget) (p : Phase j n) → Good-phase p → Narrower p (turn g p)
      turn-within g (adding s) h = onward (limits s) (limits s′) (limits-now (turn g (adding s)))
          (turns-within how as us U ((for-threes g , left-for (for-fours g) f) ∷ []) s h)
          (onward (limits s′) (limits-now q) (limits-now (directly (for-direct g) q)) (on-from-within s′ f (stand s′)) (directly-within (for-direct g) q))
        where
        s′ = fst (turn-unless (for-threes g , for-fours g) s)
        f  = snd (turn-unless (for-threes g , for-fours g) s)
        q  = on-from s′ f (stand s′)
      turn-within g p@(counting _ _ _) h = directly-within (for-direct g) p

    within : (gs : List Budget) (p : Phase j n) → Good-phase p → Narrower p (turns gs p)
    within []       p h = same (limits-now p)
    within (g ∷ gs) p h = onward (limits-now p) (limits-now (turn g p)) (limits-now (turns gs (turn g p))) (turn-within g p h) (within gs (turn g p) (turn-good g p h))

    --------------------------------------------------------------------
    -- 4. Enough

    -- With enough for the regions that are open, one turn gives the number, whatever was paid before.
    enough-ends : (g : Budget) (s : State n) (f : Maybe (Found n)) (c : Count j) → Good-phase (counting s f c) → all-need (parts c) ≤ for-direct g →
                  (lowest (limits-now (turn g (counting s f c))) ≡ size us) × (highest (limits-now (turn g (counting s f c))) ≡ size us)
    enough-ends g s f c (h , k) m = direct-ends which as (ledger s) (Good.sound h) us U (for-direct g) c k m

    -- And at the change, at most a solve for each choice of two or more members of a region is needed.
    change-ends : (g : Budget) (s : State n) (f : Maybe (Found n)) (k : Limits) → Good how as us U s → Inside k (size us) → in-regions {j} (regions (ledger s)) ≤ for-direct g →
                  (lowest (limits-now (turn g (change s f k))) ≡ size us) × (highest (limits-now (turn g (change s f k))) ≡ size us)
    change-ends g s f k h i m = enough-ends g s f c (change-good s f k h i)
        (≤-trans (all-need (parts c)) (in-regions {j} (regions (ledger s))) (for-direct g) (needed-at-first which as N (ledger s) k) m)
      where c = begun which as N (ledger s) k

    -- From safe limits and a sound ledger
    module _ (t : Ledger n) (s : T.Sound as t) (k : Limits) (i : Inside k (size us)) (ps : List (Question n)) (gs : List Budget) where
      private
        start = begin t k ps
        first = Turns.begin how as N t k ps

        -- CA36R keeps to itself that it begins well. All parts of that are public.
        first-good : Good how as us U first
        first-good = record { sound = kept (meets k) ; sound₄ = none-yet (meets k) ; inside = safe-before how as us U t s k i ps [] ; holds = says (stand first) refl }
          where
          kept : (c : Bool) → T.Sound as (ledger (look-if N t [] k ps c))
          kept true  = s
          kept false = s
          none-yet : (c : Bool) → F.Sound₄ as (answers (look-if N t [] k ps c))
          none-yet true  = tt
          none-yet false = tt
          says : (r : Stand n) → stand first ≡ r → Says as (limits first) (stand first)
          says settled      e = subst (Says as (limits first)) (sym e) (subst (λ l → (highest (limits first) ≤ᵇ l) ≡ true) (sym (fst both)) (subst (λ h → (h ≤ᵇ size us) ≡ true) (sym (snd both)) (itself (size us))))
            where both = settled-is how as us U t s k i ps [] e
          says (too-many f) e = subst (Says as (limits first)) (sym e) (five-right how as us U t s k i ps [] f e)
          says (lacks _ _)  e = subst (Says as (limits first)) (sym e) tt
          says (lacks₄ _ _) e = subst (Says as (limits first)) (sym e) tt

      safe : Inside (limits-now (turns gs start)) (size us)
      safe = inside-now (turns gs start) (turns-are-good gs start first-good)

  ----------------------------------------------------------------------
  -- 5. Direct counting pays no more than its budgets. This holds for any ledger.

  private
    directly-pays : (b : Nat) (p : Phase j n) → paid-directly (directly b p) ≤ b + paid-directly p
    directly-pays b (adding s)       = tt
    directly-pays b (counting s f c) = not-more b c

  on-from-pays : (s : State n) (f : Maybe (Found n)) (r : Stand n) → paid-directly (on-from s f r) ≡ 0
  on-from-pays s (just _) r            = nothing-at-first which as N (ledger s) _
  on-from-pays s nothing  (too-many _) = nothing-at-first which as N (ledger s) _
  on-from-pays s nothing  settled      = refl
  on-from-pays s nothing  (lacks _ _)  = refl
  on-from-pays s nothing  (lacks₄ _ _) = refl

  turn-pays : (g : Budget) (p : Phase j n) → paid-directly (turn g p) ≤ for-direct g + paid-directly p
  turn-pays g (adding s) = subst (λ q → paid-directly (turn g (adding s)) ≤ for-direct g + q) (on-from-pays s′ f (stand s′)) (directly-pays (for-direct g) (on-from s′ f (stand s′)))
    where
    s′ = fst (turn-unless (for-threes g , for-fours g) s)
    f  = snd (turn-unless (for-threes g , for-fours g) s)
  turn-pays g p@(counting _ _ _) = directly-pays (for-direct g) p

  no-more-than : (gs : List Budget) (p : Phase j n) → paid-directly (turns gs p) ≤ budgets gs + paid-directly p
  no-more-than []       p = ≤-refl (paid-directly p)
  no-more-than (g ∷ gs) p = ≤-trans (paid-directly (turns gs (turn g p))) (budgets gs + paid-directly (turn g p)) ((for-direct g + budgets gs) + paid-directly p) (no-more-than gs (turn g p))
    (subst (budgets gs + paid-directly (turn g p) ≤_) moved (more-below (budgets gs) (turn-pays g p)))
    where
    moved : budgets gs + (for-direct g + paid-directly p) ≡ (for-direct g + budgets gs) + paid-directly p
    moved = trans (sym (+-assoc (budgets gs) (for-direct g) (paid-directly p))) (cong (_+ paid-directly p) (+-comm (budgets gs) (for-direct g)))
