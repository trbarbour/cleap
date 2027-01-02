{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38K, the limits of every policy, for all blocks, any hints and any credit.
--
-- * The number of the union is between them (`safe`).
-- * Enough credit gives the number (`ends`). `Enough` says how much that is for a policy that ends with direct counting. The two others can be left with
--   limits that don't meet, whatever the credit, and so there is no such amount for them here.
-- * One amount, known from the number of blocks alone, is enough for the chosen policy (`chosen-ends`).
module CA38K.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest)
open import CA13H.Language using (Val ; Var)
open import CA15C.Finite using (size ; val-discrete)
open import CA23F.Numbers using (≤-trans ; ≤-more)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; lowest ; highest ; larger ; planned ; fresh)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (zeros-empty) renaming (module Around to Zero)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA35D.Right using (module Covering)
open import CA35D.Triples using (verdict ; closed-by)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Spent using (module Kept ; all-spent)
open import CA35S.Triples using (look-for)
open import CA36D.Client using (module Regional)
open import CA36D.Regions using (regions)
open import CA36D.Resumed using () renaming (module Around to By-region)
open import CA36F.Batch using (Plan)
open import CA36R.After using (each-question)
open import CA36R.Client using (State ; Four ; answers ; limits ; stand) renaming (ledger to its-own ; module Turns to Sum)
open import CA36R.Right using (module For)
open import CA37F.Anchor using (module Stops)
open import CA37G.OfBlocks using (unknown-around ; from-unknown)
open import CA37G.Packed using (members ; choices)
open import CA37R.Client using (Budget ; budget ; adding ; counting ; module Resolve)
open import CA37R.Parts using (parts ; begun ; direct)
open import CA37R.PartsRight using (Inside ; begun-good ; direct-good ; direct-ends ; needed-at-first ; in-regions ; all-need)
open import CA37R.Right using () renaming (safe to joined-safe)
open import CA38K.First

open import CA38K.Bound using (no-dearer ; enough-for-all)

private variable
  j n : Nat

Meet-at : Limits → Nat → Set
Meet-at k u = (lowest k ≡ u) × (highest k ≡ u)

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → choose c b a ≤ z
    by true  = q
    by false = p

module _ {j n : Nat} (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (period : Maybe Nat) where
  private
    N  = each tuples as
    zs = Zeros.proved way as tried
    module Client = Regional which 0 joint tuples as N upper-first period
    module R = Resolve which how as N
    module S = Stops how as N (2 ∷ [])
    module T = Sum how as N
  open Run which how as N zs period

  private
    at-end : (credit probes : Nat) → Client.State
    at-end = ordinarily

    asked-all : (s : Client.State) → size (asked s) ≡ size (Client.paid s)
    asked-all s = go (Client.paid s)
      where
      go : (qs : List (Asked n)) → size (each-question qs) ≡ size qs
      go []       = refl
      go (_ ∷ qs) = cong suc (go qs)

    client-within : (a b : Nat) → size (Client.paid (at-end a b)) ≤ a
    client-within a b = subst (size (Client.paid (at-end a b)) ≤_)
      (all-spent (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Client.learn Client.keep (look-for N) a (Client.opening zs b)) (≤-more (size (Client.paid (at-end a b))) (snd (Client.spend a (Client.opening zs b))))

  ----------------------------------------------------------------------
  -- 1. The limits

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      open For j using (module T ; module E)
      module Verdict = Covering (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
      module Regions = By-region (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

      none-shared = zeros-empty way as tried

      sound : (a b : Nat) → T.Sound as (Client.its-ledger (at-end a b))
      sound a b = Regions.ledger-sound as us U which zs none-shared upper-first period 0 b a

      -- The limits before the verdict. CA36R.After keeps this to itself.
      Good : Known n → Limits → Set
      Good t k = T.Sound as (ledger t) × E.Inside k (size us)

      enclosed : (t : Known n) → T.Sound as (ledger t) → E.Inside (bounds-of which 0 N t) (size us)
      enclosed t s = Upper.many-enclosed (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as which (ledger t) s (planned (ledger t)) us U

      checked : (t : Known n) (k : Limits) → Good t k → Good t (narrower k (bounds-of which 0 N t))
      checked t k (s , l , m) = s , larger-least (lowest k) (lowest (bounds-of which 0 N t)) (size us) l (fst i) , smaller-greatest (highest k) (highest (bounds-of which 0 N t)) (size us) m (snd i)
        where i = enclosed t s

      after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (Client.learn t q) k
      after-solve t k q _ (s , i) = subst (T.Sound as) (sym (learns joint tuples as N t q)) (T.solved-sound as (ledger t) (question q) s) , i

      after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (Client.keep t q) k
      after-probe t k q _ (s , i) =
        Record.Around.each-answer (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right all-orders as (T.Sound as) (λ l q s → T.solved-sound as l q s) t q s , i

      kept : (a b : Nat) → let c = Client.client (at-end a b) in Good (Client.ledger-of c) (Client.best c)
      kept a b = Kept.spend-keeps (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Client.learn Client.keep (look-for N) Good checked after-solve after-probe a (Client.opening zs b)
        (Keeps.next-keeps (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Good checked upper-first _ _ (at-first , enclosed (known (with-zeros zs (fresh N)) 0 0) at-first))
        where
        at-first = Zero.zeros-sound (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as zs none-shared

      -- And after the verdict
      limits-inside : (a b : Nat) → Inside (Client.limits (at-end a b)) (size us)
      limits-inside a b = by (meets k)
        where
        t = Client.its-ledger (at-end a b)
        k = Client.best (Client.client (at-end a b))
        by : (c : Bool) → Inside (choose c k (closed-by (verdict N t) k)) (size us)
        by true  = snd (kept a b)
        by false = Verdict.closed-inside as t (sound a b) us U k (snd (kept a b))

      -- CA38K's turn is one of CA37R's, with these budgets.
      budgets : Nat → State n → Budget
      budgets a s₀ = budget (for-threes a s₀) (for-fours a s₀ s₁) (for-direct a s₀ (T′.fours (S.left-for (for-fours a s₀ s₁) (S.look-first (stand s₁) (its-own s₁) (answers s₁))) s₁))
        where
        module T′ = Sum how as N
        s₁ = T′.threes (for-threes a s₀) s₀

      one-of-its-turns : (a : Nat) (s₀ : State n) → in-turn a s₀ ≡ R.turn (budgets a s₀) (adding s₀)
      one-of-its-turns a s₀ = refl

    -- The number of the union is between the limits of every policy, whatever the credit.
    safe : (p : Policy) (a : Nat) → Inside (limits-at (run p a)) (size us)
    safe straight  a = unknown-around as us U (a ∷ [])
    safe (after k) a = fst (direct-good which as (Client.its-ledger s) (sound b 0) us U (a - size (Client.paid s)) (begun which as N (Client.its-ledger s) (Client.limits s))
        (begun-good which as (Client.its-ledger s) (sound b 0) us U (Client.limits s) (limits-inside b 0)))
      where
      b = smaller k a
      s = at-end b 0
    safe ordinary  a = Regions.by-region-right as us U which (Client.its-ledger (at-end a a)) (sound a a) (Client.limits (at-end a a)) (limits-inside a a)
    safe joined    a = joined-safe which how as us U (Client.its-ledger s) (sound a 0) (Client.best (Client.client s)) (snd (kept a 0)) (asked s) (budgets a (sum-of s) ∷ [])
      where s = at-end a 0

    --------------------------------------------------------------------
    -- 2. Enough credit

    -- For `after k`, what is left when direct counting begins
    Enough : Policy → Nat → Set
    Enough straight  a = choices {j} n ≤ a
    Enough (after k) a = in-regions {j} (regions (Client.its-ledger s)) ≤ a - size (Client.paid s)
      where s = at-end (smaller k a) 0
    Enough ordinary  _ = ⊥
    Enough joined    _ = ⊥

    ends : (p : Policy) (a : Nat) → Enough p a → Meet-at (limits-at (run p a)) (size us)
    ends straight  a m = from-unknown as us U a (≤-trans (choices {j} (size (members as))) (choices {j} n) a (enough-for-all as) m)
    ends (after k) a m = direct-ends which as t (sound b 0) us U (a - size (Client.paid s)) c (begun-good which as t (sound b 0) us U (Client.limits s) (limits-inside b 0))
        (≤-trans (all-need (parts c)) (in-regions {j} (regions t)) (a - size (Client.paid s)) (needed-at-first which as N t (Client.limits s)) m)
      where
      b = smaller k a
      s = at-end b 0
      t = Client.its-ledger s
      c = begun which as N t (Client.limits s)
    ends ordinary  a ()
    ends joined    a ()

    private
      either-is-enough : (a : Nat) → choices {j} n ≤ a → (gs : List (List (Var n))) → regions (Client.its-ledger (Client.opening zs 0)) ≡ gs → Enough chosen a
      either-is-enough a m []           e = subst (λ p → Enough p a) (sym (cong by-number e)) m
      either-is-enough a m (g ∷ [])     e = subst (λ p → Enough p a) (sym (cong by-number e)) m
      either-is-enough a m (g ∷ h ∷ gs) e = subst (λ p → Enough p a) (sym (cong by-number e)) (≤-trans (in-regions {j} (regions t)) (choices {j} n) a (no-dearer {j} t) m)
        where t = Client.its-ledger (Client.opening zs 0)

    -- 2ⁿ - n - 1 is enough for n blocks, whichever of the two is chosen.
    chosen-ends : (a : Nat) → choices {j} n ≤ a → Meet-at (limits-at (run chosen a)) (size us)
    chosen-ends a m = ends chosen a (either-is-enough a m (regions (Client.its-ledger (Client.opening zs 0))) refl)
