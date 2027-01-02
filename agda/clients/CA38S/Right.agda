{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38S, the client as a whole, for all blocks, every sound ledger and safe limits. After any budgets, in any number of turns:
--
-- * the number of the union is between the limits (`safe`), and they are never wider than before (`within`);
-- * the book has one entry for five blocks, and each entry is certified (`one-entry-each`): so nothing counts twice, also if the gathering stops and
--   goes on;
-- * to gather in two turns is the same as in one (`in-two-turns`);
-- * if the direct budget is enough for the open regions, both limits are the number (`enough-ends`, `change-ends`);
-- * direct counting pays no more than its budgets (`no-more-than`).
module CA38S.Right where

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
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits ; lowest ; highest ; larger)
open import CA30R.Spend using (Question)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA35D.Right using (All-in)
open import CA34H.Cliques using (names)
open import CA36D.Regions using (regions)
open import CA33D.Classes using (Reading ; reading ; all-singles ; read)
open import CA36E.Quads
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; Stand ; ledger ; answers ; limits ; stand ; settled ; too-many ; lacks ; lacks₄ ; look-if ; module Turns)
open import CA36R.Right using (module For ; Good ; Says ; turns-good ; turns-within ; settled-is ; five-right) renaming (safe to safe-before)
open import CA37F.Anchor using (Found ; found ; shares ; keep)
open import CA37R.Client using (at-least-with ; lower-with ; raised)
open import CA37R.Excess using (module Certified)
open import CA37R.Parts using (Count ; whole ; parts ; begun ; direct ; paid-in-all)
open import CA37R.PartsRight using (Inside ; Good-count ; begun-good ; direct-good ; direct-ends ; direct-within ; all-need ; in-regions ; needed-at-first ; not-more ; begun-within ; nothing-at-first)
open import CA38E.Blocks using (module Of ; may-be-added)
open import CA38E.Evidence hiding (total)
open import CA38E.Right using (keys ; never-less)
open import CA38E.Subsets using (Apart)
import CA38F.Right as Scan
open import CA38F.Stream using (members ; leave)
open import CA38S.Client
open import CA38S.Gather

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

  is-above : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
  is-above zero    b       ()
  is-above (suc a) zero    _ = tt
  is-above (suc a) (suc b) e = is-above a b e

  more-high : (a b : Nat) → b ≤ larger a b
  more-high a b = by (a ≤ᵇ b) refl
    where
    by : (c : Bool) → (a ≤ᵇ b) ≡ c → b ≤ choose c b a
    by true  _ = ≤-refl b
    by false e = is-above a b e

  larger-grows : (a b a′ b′ : Nat) → a ≤ a′ → b ≤ b′ → larger a b ≤ larger a′ b′
  larger-grows a b a′ b′ p q = larger-least a b (larger a′ b′) (≤-trans a a′ (larger a′ b′) p (more-low a′ b′)) (≤-trans b b′ (larger a′ b′) q (more-high a′ b′))

  minus-grows : (a b c : Nat) → a ≤ b → a - c ≤ b - c
  minus-grows a       b       zero    h = h
  minus-grows zero    b       (suc c) h = tt
  minus-grows (suc a) zero    (suc c) ()
  minus-grows (suc a) (suc b) (suc c) h = minus-grows a b c h

  lower-grows : (e e′ s : Nat) (P R : Reading n) (q : Nat) → e ≤ e′ → lower-with e s P R q ≤ lower-with e′ s P R q
  lower-grows e e′ s (reading p [])      (reading r [])      q h = minus-grows ((s + r) + e) ((s + r) + e′) (p + q) (≤-plus (s + r) (s + r) e e′ (≤-refl (s + r)) h)
  lower-grows e e′ s (reading _ [])      (reading _ (_ ∷ _)) q h = tt
  lower-grows e e′ s (reading _ (_ ∷ _)) R                   q h = tt

  greatest-grows : (f g : Var n → Nat) (is : List (Var n)) → ((i : Var n) → f i ≤ g i) → greatest f is ≤ greatest g is
  greatest-grows f g []       h = tt
  greatest-grows f g (i ∷ is) h = larger-grows (f i) (greatest f is) (g i) (greatest g is) (h i) (greatest-grows f g is h)

  best-grows : (es : List (Entry n)) (b : Book n) → best b ≤ best (take-in es b)
  best-grows         []       b = ≤-refl (best b)
  best-grows {n = n} (e ∷ es) b = ≤-trans (best b) (best (note e b)) (best (take-in es (note e b)))
    (greatest-grows (λ i → pivot i b) (λ i → pivot i (note e b)) (names (everyone n)) (λ i → never-less i e b)) (best-grows es (note e b))

  Narrower : Limits → Limits → Set
  Narrower k l = (lowest k ≤ lowest l) × (highest l ≤ highest k)

  same : (k : Limits) → Narrower k k
  same k = ≤-refl (lowest k) , ≤-refl (highest k)

  onward : (k l m : Limits) → Narrower k l → Narrower l m → Narrower k m
  onward k l m (a , b) (c , e) = ≤-trans (lowest k) (lowest l) (lowest m) a c , ≤-trans (highest m) (highest l) (highest k) e b

-- More evidence never lowers the limit.
more-evidence : (ns : Family Nat n) (s : State n) (b : Nat) (fs : List (Found n)) (G : Gathered n) → lowest (limits-with ns s (book G)) ≤ lowest (limits-with ns s (book (gather b fs G)))
more-evidence ns s b fs (gathered p old) = larger-grows (lowest (limits s)) (under old) (lowest (limits s)) (under new) (≤-refl (lowest (limits s)))
    (lower-grows (best old) (best new) (all-singles ns) (read ns t (pairs-in g)) (read ns t (triples-in g)) (total (add-up ns t (answers s) (uncovered-in ns t g))) (best-grows es old))
  where
  t     = ledger s
  g     = all-groups t
  es    = entries-of (keep b (leave p fs))
  new   = take-in es old
  under : Book _ → Nat
  under b = at-least-with (best b) ns t (answers s)

module _ {j n : Nat} (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) where
  private
    N = each tuples as
    module C = Certified (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module S = Scan.General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module E = Of j
    module T₄ = Turns how as N
  open Resolve which how as N

  ----------------------------------------------------------------------
  -- 1. What holds by definition

  -- The gathering goes on from where it has stopped.
  goes-on : (g : Budget) (s : State n) (G : Gathered n) → for-direct g ≡ 0 → turn g (gathering s G) ≡ gathering s (gather (for-evidence g) (certificates N s) G)
  goes-on g s G e = cong (λ b → settle b s (gather (for-evidence g) (certificates N s) G)) e

  in-two-turns : (b c x x′ y y′ d : Nat) (s : State n) (G : Gathered n) →
                 turn (budget x′ c y′ d) (turn (budget x b y 0) (gathering s G)) ≡ turn (budget x′ (b + c) y′ d) (gathering s G)
  in-two-turns b c x x′ y y′ d s G = cong (settle d s) (in-parts b c (certificates N s) G)

  -- While counting directly, what the sum and the evidence were worth stays as it is.
  stays : (g : Budget) (s : State n) (G : Gathered n) (c : Count j) → turn g (counting s G c) ≡ counting s G (direct (for-direct g) c)
  stays g s G c = refl

  paid-directly : Phase j n → Nat
  paid-directly (adding _)       = 0
  paid-directly (gathering _ _)  = 0
  paid-directly (counting _ _ c) = paid-in-all (parts c)

  budgets : List Budget → Nat
  budgets []       = 0
  budgets (g ∷ gs) = for-direct g + budgets gs

  the-book : Phase j n → Book n
  the-book (adding _)       = []
  the-book (gathering _ G)  = book G
  the-book (counting _ G _) = book G

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    open For j using (module T ; module F)

    --------------------------------------------------------------------
    -- 2. Evidence

    private
      -- A certificate of the scan is one for the book.
      scanned : (f : Found n) → S.Right-five as f → E.Certified as (entry f)
      scanned (found (five a b c e o) k) (d , z , h , l) = E.certified as (a ∷ b ∷ c ∷ e ∷ o ∷ []) refl d z h (suc k) l

      some-of : (b p : Nat) (fs : List (Found n)) → All-in (S.Right-five as) fs → All-in (E.Certified as) (entries-of (keep b (leave p fs)))
      some-of zero    zero    fs       h        = tt
      some-of (suc b) zero    []       h        = tt
      some-of (suc b) zero    (f ∷ fs) (h , hs) = scanned f h , some-of b zero fs hs
      some-of zero    (suc p) []       h        = tt
      some-of (suc b) (suc p) []       h        = tt
      some-of b       (suc p) (f ∷ fs) (_ , hs) = some-of b p fs hs

    gather-good : (s : State n) → Good how as us U s → (b : Nat) (G : Gathered n) → E.Good as (book G) → E.Good as (book (gather b (certificates N s) G))
    gather-good s h b (gathered p old) = E.take-in-good as (entries-of (keep b (leave p (certificates N s)))) old
      (some-of b p (certificates N s) (S.stream-right as (ledger s) (Good.sound h) (answers s) (Good.sound₄ h) (2 ∷ [])))

    -- The best pivot of a good book, in the lower limit
    evidence-safe : (s : State n) → Good how as us U s → (b : Book n) → E.Good as b → at-least-with (best b) N (ledger s) (answers s) ≤ size us
    evidence-safe s h b g = C.with-excess-right as (answers s) (Good.sound₄ h) (ledger s) (Good.sound h) us U (best b) (may-be-added as us U b g)

    --------------------------------------------------------------------
    -- 3. Good phases

    Good-phase : Phase j n → Set
    Good-phase (adding s)       = Good how as us U s
    Good-phase (gathering s G)  = Good how as us U s × E.Good as (book G)
    Good-phase (counting s G c) = Σ (Good how as us U s) λ h → E.Good as (book G) × Good-count which as (ledger s) (Good.sound h) us U c

    private
      limits-with-safe : (s : State n) → Good how as us U s → (b : Book n) → E.Good as b → Inside (limits-with N s b) (size us)
      limits-with-safe s h b g = larger-least (lowest (limits s)) (at-least-with (best b) N (ledger s) (answers s)) (size us) (fst (Good.inside h)) (evidence-safe s h b g) , snd (Good.inside h)

      change-good : (s : State n) (G : Gathered n) (k : Limits) (b : Nat) → Good how as us U s → E.Good as (book G) → Inside k (size us) → Good-phase (change s G k b)
      change-good s G k b h g i = h , g , direct-good which as (ledger s) (Good.sound h) us U b (begun which as N (ledger s) k) (begun-good which as (ledger s) (Good.sound h) us U k i)

      settle-good : (b : Nat) (s : State n) (G : Gathered n) → Good how as us U s → E.Good as (book G) → Good-phase (settle b s G)
      settle-good zero    s G h g = h , g
      settle-good (suc b) s G h g = change-good s G (limits-with N s (book G)) (suc b) h g (limits-with-safe s h (book G) g)

      after-fours-good : (b : Nat) (s : State n) (r : Stand n) → Good how as us U s → Good-phase (after-fours b s r)
      after-fours-good b s (too-many _) h = change-good s nothing-yet (limits s) b h (tt , tt) (Good.inside h)
      after-fours-good b s settled      h = h
      after-fours-good b s (lacks _ _)  h = h
      after-fours-good b s (lacks₄ _ _) h = h

      threes-good : (b : Nat) (s : State n) → Good how as us U s → Good how as us U (T₄.threes b s)
      threes-good b s h = turns-good how as us U ((b , 0) ∷ []) s h

      fours-good : (b : Nat) (s : State n) → Good how as us U s → Good how as us U (T₄.fours b s)
      fours-good b s h = turns-good how as us U ((0 , b) ∷ []) s h

      looked-good : (g : Budget) (s : State n) (G : Gathered n) → Good how as us U s → E.Good as (book G) → Good-phase (looked g s G)
      looked-good g s (gathered _ [])        h _ = after-fours-good (for-direct g) (T₄.fours (for-fours g) s) (stand (T₄.fours (for-fours g) s)) (fours-good (for-fours g) s h)
      looked-good g s G@(gathered _ (_ ∷ _)) h e = settle-good (for-direct g) s G h e

      after-threes-good : (g : Budget) (s : State n) (r : Stand n) → Good how as us U s → Good-phase (after-threes g s r)
      after-threes-good g s (lacks₄ _ _) h = looked-good g s (gather (for-evidence g) (certificates N s) nothing-yet) h (gather-good s h (for-evidence g) nothing-yet (tt , tt))
      after-threes-good g s (too-many f) h = after-fours-good (for-direct g) s (too-many f) h
      after-threes-good g s settled      h = h
      after-threes-good g s (lacks _ _)  h = h

    turn-good : (g : Budget) (p : Phase j n) → Good-phase p → Good-phase (turn g p)
    turn-good g (adding s)       h           = after-threes-good g (T₄.threes (for-threes g) s) (stand (T₄.threes (for-threes g) s)) (threes-good (for-threes g) s h)
    turn-good g (gathering s G)  (h , e)     = settle-good (for-direct g) s (gather (for-evidence g) (certificates N s) G) h (gather-good s h (for-evidence g) G e)
    turn-good g (counting s G c) (h , e , k) = h , e , direct-good which as (ledger s) (Good.sound h) us U (for-direct g) c k

    turns-are-good : (gs : List Budget) (p : Phase j n) → Good-phase p → Good-phase (turns gs p)
    turns-are-good []       p h = h
    turns-are-good (g ∷ gs) p h = turns-are-good gs (turn g p) (turn-good g p h)

    inside-now : (p : Phase j n) → Good-phase p → Inside (limits-now N p) (size us)
    inside-now (adding s)       h           = Good.inside h
    inside-now (gathering s G)  (h , e)     = limits-with-safe s h (book G) e
    inside-now (counting s G c) (_ , _ , k) = fst k

    good-book : (p : Phase j n) → Good-phase p → E.Good as (the-book p)
    good-book (adding s)       _           = tt , tt
    good-book (gathering s G)  (_ , e)     = e
    good-book (counting s G c) (_ , e , _) = e

    --------------------------------------------------------------------
    -- 4. The limits are never wider than before.

    private
      counts-within : (b : Nat) (s : State n) (k : Limits) → Narrower k (whole (direct b (begun which as N (ledger s) k)))
      counts-within b s k = onward k (whole c) (whole (direct b c)) (begun-within which as N (ledger s) k) (direct-within b c)
        where c = begun which as N (ledger s) k

      with-within : (s : State n) (b : Book n) → Narrower (limits s) (limits-with N s b)
      with-within s b = more-low (lowest (limits s)) (at-least-with (best b) N (ledger s) (answers s)) , ≤-refl (highest (limits s))

      settle-within : (b : Nat) (s : State n) (G : Gathered n) → Narrower (limits-with N s (book G)) (limits-now N (settle b s G))
      settle-within zero    s G = same (limits-with N s (book G))
      settle-within (suc b) s G = counts-within (suc b) s (limits-with N s (book G))

      fours-within : (b : Nat) (s : State n) (r : Stand n) → Narrower (limits s) (limits-now N (after-fours b s r))
      fours-within b s (too-many _) = counts-within b s (limits s)
      fours-within b s settled      = same (limits s)
      fours-within b s (lacks _ _)  = same (limits s)
      fours-within b s (lacks₄ _ _) = same (limits s)

      looked-within : (g : Budget) (s : State n) (G : Gathered n) → Good how as us U s → Narrower (limits s) (limits-now N (looked g s G))
      looked-within g s (gathered _ [])        h = onward (limits s) (limits s′) (limits-now N (after-fours (for-direct g) s′ (stand s′)))
          (turns-within how as us U ((0 , for-fours g) ∷ []) s h) (fours-within (for-direct g) s′ (stand s′))
        where s′ = T₄.fours (for-fours g) s
      looked-within g s G@(gathered _ (_ ∷ _)) h = onward (limits s) (limits-with N s (book G)) (limits-now N (settle (for-direct g) s G)) (with-within s (book G)) (settle-within (for-direct g) s G)

      threes-within : (g : Budget) (s : State n) (r : Stand n) → Good how as us U s → Narrower (limits s) (limits-now N (after-threes g s r))
      threes-within g s (lacks₄ _ _) h = looked-within g s (gather (for-evidence g) (certificates N s) nothing-yet) h
      threes-within g s (too-many f) h = fours-within (for-direct g) s (too-many f)
      threes-within g s settled      h = same (limits s)
      threes-within g s (lacks _ _)  h = same (limits s)

      turn-within : (g : Budget) (p : Phase j n) → Good-phase p → Narrower (limits-now N p) (limits-now N (turn g p))
      turn-within g (adding s) h = onward (limits s) (limits s′) (limits-now N (turn g (adding s)))
          (turns-within how as us U ((for-threes g , 0) ∷ []) s h) (threes-within g s′ (stand s′) (threes-good (for-threes g) s h))
        where s′ = T₄.threes (for-threes g) s
      turn-within g (gathering s G)  h = onward (limits-with N s (book G)) (limits-with N s (book G′)) (limits-now N (settle (for-direct g) s G′))
          (more-evidence N s (for-evidence g) (certificates N s) G , ≤-refl (highest (limits s))) (settle-within (for-direct g) s G′)
        where G′ = gather (for-evidence g) (certificates N s) G
      turn-within g (counting s G c) h = direct-within (for-direct g) c

    within : (gs : List Budget) (p : Phase j n) → Good-phase p → Narrower (limits-now N p) (limits-now N (turns gs p))
    within []       p h = same (limits-now N p)
    within (g ∷ gs) p h = onward (limits-now N p) (limits-now N (turn g p)) (limits-now N (turns gs (turn g p))) (turn-within g p h) (within gs (turn g p) (turn-good g p h))

    --------------------------------------------------------------------
    -- 5. Enough

    enough-ends : (g : Budget) (s : State n) (G : Gathered n) (c : Count j) → Good-phase (counting s G c) → all-need (parts c) ≤ for-direct g →
                  (lowest (limits-now N (turn g (counting s G c))) ≡ size us) × (highest (limits-now N (turn g (counting s G c))) ≡ size us)
    enough-ends g s G c (h , _ , k) m = direct-ends which as (ledger s) (Good.sound h) us U (for-direct g) c k m

    -- From gathering, one turn with a solve for each choice of two or more members of a region is enough.
    change-ends : (b : Nat) (s : State n) (G : Gathered n) → Good how as us U s → E.Good as (book G) → in-regions {j} (regions (ledger s)) ≤ suc b →
                  (lowest (limits-now N (settle (suc b) s G)) ≡ size us) × (highest (limits-now N (settle (suc b) s G)) ≡ size us)
    change-ends b s G h e m = direct-ends which as (ledger s) (Good.sound h) us U (suc b) c (begun-good which as (ledger s) (Good.sound h) us U k (limits-with-safe s h (book G) e))
        (≤-trans (all-need (parts c)) (in-regions {j} (regions (ledger s))) (suc b) (needed-at-first which as N (ledger s) k) m)
      where
      k = limits-with N s (book G)
      c = begun which as N (ledger s) k

    --------------------------------------------------------------------
    -- 6. From safe limits and a sound ledger

    module _ (t : Ledger n) (s : T.Sound as t) (k : Limits) (i : Inside k (size us)) (ps : List (Question n)) (gs : List Budget) where
      private
        start = begin t k ps
        first = Turns.begin how as N t k ps

        -- As in CA37R, which keeps it to itself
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

      safe : Inside (limits-now N (turns gs start)) (size us)
      safe = inside-now (turns gs start) (turns-are-good gs start first-good)

      -- However often a five came, in however many turns
      one-entry-each : Apart (keys (the-book (turns gs start))) × All-in (E.Certified as) (the-book (turns gs start))
      one-entry-each = good-book (turns gs start) (turns-are-good gs start first-good)

  ----------------------------------------------------------------------
  -- 7. What direct counting pays. This holds for any ledger.

  private
    begins : (b : Nat) (s : State n) (k : Limits) → paid-in-all (parts (direct b (begun which as N (ledger s) k))) ≤ b + 0
    begins b s k = subst (λ q → paid-in-all (parts (direct b c)) ≤ b + q) (nothing-at-first which as N (ledger s) k) (not-more b c)
      where c = begun which as N (ledger s) k

    settle-pays : (b : Nat) (s : State n) (G : Gathered n) → paid-directly (settle b s G) ≤ b + 0
    settle-pays zero    s G = tt
    settle-pays (suc b) s G = begins (suc b) s (limits-with N s (book G))

    fours-pay : (b : Nat) (s : State n) (r : Stand n) → paid-directly (after-fours b s r) ≤ b + 0
    fours-pay b s (too-many _) = begins b s (limits s)
    fours-pay b s settled      = tt
    fours-pay b s (lacks _ _)  = tt
    fours-pay b s (lacks₄ _ _) = tt

    looked-pays : (g : Budget) (s : State n) (G : Gathered n) → paid-directly (looked g s G) ≤ for-direct g + 0
    looked-pays g s (gathered _ [])        = fours-pay (for-direct g) (T₄.fours (for-fours g) s) (stand (T₄.fours (for-fours g) s))
    looked-pays g s G@(gathered _ (_ ∷ _)) = settle-pays (for-direct g) s G

    threes-pay : (g : Budget) (s : State n) (r : Stand n) → paid-directly (after-threes g s r) ≤ for-direct g + 0
    threes-pay g s (lacks₄ _ _) = looked-pays g s (gather (for-evidence g) (certificates N s) nothing-yet)
    threes-pay g s (too-many f) = fours-pay (for-direct g) s (too-many f)
    threes-pay g s settled      = tt
    threes-pay g s (lacks _ _)  = tt

  turn-pays : (g : Budget) (p : Phase j n) → paid-directly (turn g p) ≤ for-direct g + paid-directly p
  turn-pays g (adding s)       = threes-pay g (T₄.threes (for-threes g) s) (stand (T₄.threes (for-threes g) s))
  turn-pays g (gathering s G)  = settle-pays (for-direct g) s (gather (for-evidence g) (certificates N s) G)
  turn-pays g (counting s G c) = not-more (for-direct g) c

  no-more-than : (gs : List Budget) (p : Phase j n) → paid-directly (turns gs p) ≤ budgets gs + paid-directly p
  no-more-than []       p = ≤-refl (paid-directly p)
  no-more-than (g ∷ gs) p = ≤-trans (paid-directly (turns gs (turn g p))) (budgets gs + paid-directly (turn g p)) ((for-direct g + budgets gs) + paid-directly p) (no-more-than gs (turn g p))
    (subst (budgets gs + paid-directly (turn g p) ≤_) moved (≤-plus (budgets gs) (budgets gs) (paid-directly (turn g p)) (for-direct g + paid-directly p) (≤-refl (budgets gs)) (turn-pays g p)))
    where
    moved : budgets gs + (for-direct g + paid-directly p) ≡ (for-direct g + budgets gs) + paid-directly p
    moved = trans (sym (+-assoc (budgets gs) (for-direct g) (paid-directly p))) (cong (_+ paid-directly p) (+-comm (budgets gs) (for-direct g)))
