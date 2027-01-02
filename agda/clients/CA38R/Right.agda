{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R, both ways with the cap and without it, for all blocks, any hints and any credit.
--
-- * Without the cap they are CA38K's policies `straight` and `after` with all of the credit (`as-before`).
-- * The number of the union is between the limits (`safe`), and with the cap the upper one is never above 2^j (`low-enough`).
-- * No more is spent than the credit, whoever spends it (`within`).
-- * Enough credit gives the number (`ends`), and it is the same amount with the cap. For n blocks 2ⁿ - n - 1 is enough if nothing comes before (`at-once-ends`).
-- * At the same credit the cap never costs a solve (`cap-never-costs`). Counting at once it never gives wider limits either (`at-once-no-wider`).
-- * No two of the direct solves are for the same blocks (`no-two-alike`, `at-once-alike`).
module CA38R.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size ; val-discrete)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; ≤-more)
open import CA27F.Exact using (Lists ; Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; tuples ; power-of ; joint)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; highest ; Limits ; lowest ; larger ; planned ; fresh)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using () renaming (Way to Hinting)
open import CA32E.Ready using (module Zeros ; with-zeros)
open import CA32E.Right using (zeros-empty) renaming (module Around to Zero)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA35D.Right using (module Covering)
open import CA35D.Triples using (verdict ; closed-by)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Spent using (module Kept ; all-spent)
open import CA35S.Triples using (look-for)
open import CA36D.Regions using (regions)
open import CA36D.Resumed using () renaming (module Around to By-region)
open import CA36F.Batch using (Plan)
open import CA36R.After using (each-question)
open import CA36R.Client using (Four)
open import CA36R.Right using (module For)
open import CA37G.Packed using (State ; paid ; members ; choices)
open import CA37R.Parts
open import CA37R.PartsRight using (Inside ; in-regions)
import CA38D.Fewer as F
open import CA38K.Bound using (enough-for-all)
open import CA38K.First using (straight ; after) renaming (module Run to Landed)
import CA38R.Fewer as Fewer
open import CA38R.First
open import CA38R.Handed
open import CA38R.Once using (Each-once) renaming (no-two-alike to regions-unlike)
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_)

private variable
  j n : Nat

private
  covers : (k m : Nat) → k ≤ m → k + (m - k) ≡ m
  covers zero    m       _ = refl
  covers (suc k) (suc m) l = cong suc (covers k m l)

  and-the-rest : (x d a : Nat) → x ≤ a → d ≤ a - x → x + d ≤ a
  and-the-rest x d a l m = subst (x + d ≤_) (covers x a l) (≤-plus x x d (a - x) (≤-refl x) m)

  itself-smaller : (a : Nat) → smaller a a ≡ a
  itself-smaller a = by (a ≤ᵇ a)
    where
    by : (c : Bool) → choose c a a ≡ a
    by true  = refl
    by false = refl

------------------------------------------------------------------------
-- 1. Both ways

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → choose c b a ≤ z
    by true  = q
    by false = p

module _ {j n : Nat} (which : {m : Nat} → Choice m) (way : Hinting j) (as : Family (Block j) n) (tried : Hints n) (period : Maybe Nat) where
  private
    N  = each tuples as
    zs = Zeros.proved way as tried
  open Run which as N zs period

  named-all : (s : Client.State) → size (asked s) ≡ size (Client.paid s)
  named-all s = go (Client.paid s)
    where
    go : (qs : List (Asked n)) → size (each-question qs) ≡ size qs
    go []       = refl
    go (_ ∷ qs) = cong suc (go qs)

  within-credit : (a : Nat) → size (Client.paid (ordinarily a)) ≤ a
  within-credit a = subst (size (Client.paid (ordinarily a)) ≤_)
    (all-spent (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Client.learn Client.keep (look-for N) a (Client.opening zs 0)) (≤-more (size (Client.paid (ordinarily a))) (snd (Client.spend a (Client.opening zs 0))))

  ----------------------------------------------------------------------
  -- 2. Both ways

  private
    -- For any state of the client
    handed-spent : (c : Cap) (a : Nat) (s : Client.State) → size (Client.paid s) ≤ a → spent (handed-over c a s) ≤ a
    handed-spent c a s l = subst (λ m → m + paid-in-all (parts (handed-on which as c (Client.its-ledger s) (Client.limits s) (a - size (Client.paid s)))) ≤ a) (sym (named-all s))
      (and-the-rest (size (Client.paid s)) _ a l (handed-pays which as c (Client.its-ledger s) (Client.limits s) (a - size (Client.paid s))))

  -- No more than the credit
  within : (w : Way) (c : Cap) (a : Nat) → spent (run w c a) ≤ a
  within at-once      c a = at-once-within as c a
  within client-first c a = handed-spent c a (ordinarily a) (within-credit a)

  low-enough : (w : Way) (a : Nat) → highest (limits-at (run w with-cap a)) ≤ power-of j
  low-enough at-once      a = at-once-low as a
  low-enough client-first a = handed-low which as (Client.its-ledger (ordinarily a)) (Client.limits (ordinarily a)) (a - size (Client.paid (ordinarily a)))

  -- No two direct solves after the client are for the same blocks, at any credit and for all regions together.
  no-two-alike : (c : Cap) (a : Nat) → Each-once as (handed-on which as c (Client.its-ledger (ordinarily a)) (Client.limits (ordinarily a)) (a - size (Client.paid (ordinarily a)))) (regions (Client.its-ledger (ordinarily a)))
  no-two-alike c a = regions-unlike as which N (Client.its-ledger (ordinarily a)) (cut-limits c j (Client.limits (ordinarily a))) (a - size (Client.paid (ordinarily a)))

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      open For j using (module T ; module E)
      module Verdict = Covering (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
      module Regions = By-region (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

      none-shared = zeros-empty way as tried

    sound : (a : Nat) → T.Sound as (Client.its-ledger (ordinarily a))
    sound a = Regions.ledger-sound as us U which zs none-shared upper-first period 0 0 a

    private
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

      kept : (a : Nat) → let c = Client.client (ordinarily a) in Good (Client.ledger-of c) (Client.best c)
      kept a = Kept.spend-keeps (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Client.learn Client.keep (look-for N) Good checked after-solve after-probe a (Client.opening zs 0)
        (Keeps.next-keeps (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Good checked upper-first _ _ (at-first , enclosed (known (with-zeros zs (fresh N)) 0 0) at-first))
        where at-first = Zero.zeros-sound (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as zs none-shared

    limits-inside : (a : Nat) → Inside (Client.limits (ordinarily a)) (size us)
    limits-inside a = by (meets k)
      where
      t = Client.its-ledger (ordinarily a)
      k = Client.best (Client.client (ordinarily a))
      by : (c : Bool) → Inside (choose c k (closed-by (verdict N t) k)) (size us)
      by true  = snd (kept a)
      by false = Verdict.closed-inside as t (sound a) us U k (snd (kept a))

    --------------------------------------------------------------------
    -- 3. The number

    safe : (w : Way) (c : Cap) (a : Nat) → Inside (limits-at (run w c a)) (size us)
    safe at-once      c a = at-once-safe as us U c a
    safe client-first c a = handed-safe which as (Client.its-ledger (ordinarily a)) (sound a) us U (Client.limits (ordinarily a)) (limits-inside a) c (a - size (Client.paid (ordinarily a)))

    -- What is enough doesn't depend on the cap.
    Enough : Way → Nat → Set
    Enough at-once      a = choices {j} n ≤ a
    Enough client-first a = in-regions {j} (regions (Client.its-ledger (ordinarily a))) ≤ a - size (Client.paid (ordinarily a))

    ends : (w : Way) (c : Cap) (a : Nat) → Enough w a → Meet-at (limits-at (run w c a)) (size us)
    ends at-once      c a m = at-once-ends as us U c a (≤-trans (choices {j} (size (members as))) (choices {j} n) a (enough-for-all as) m)
    ends client-first c a m = handed-ends which as (Client.its-ledger (ordinarily a)) (sound a) us U (Client.limits (ordinarily a)) (limits-inside a) c (a - size (Client.paid (ordinarily a))) m

    -- At the same credit
    cap-never-costs : (w : Way) (a : Nat) → spent (run w with-cap a) ≤ spent (run w without a)
    cap-never-costs at-once      a = at-once-fewer as a
    cap-never-costs client-first a = ≤-plus (size (asked (ordinarily a))) (size (asked (ordinarily a))) _ _ (≤-refl (size (asked (ordinarily a))))
      (handed-fewer which as (Client.its-ledger (ordinarily a)) (sound a) us U (Client.limits (ordinarily a)) (limits-inside a) (a - size (Client.paid (ordinarily a))))

  ----------------------------------------------------------------------
  -- 4. Without the cap these are CA38K's policies.

  module _ (how : List (Four n) → Plan n) where
    private module K = Landed which how as N zs period

    private
      with-all : (a b : Nat) → b ≡ a → handed-over without a (ordinarily a) ≡ K.handed-over a (K.ordinarily b 0)
      with-all a .a refl = refl

    as-before : (a : Nat) → (run at-once without a ≡ K.run straight a) × (run client-first without a ≡ K.run (after a) a)
    as-before a = refl , with-all a (smaller a a) (itself-smaller a)
