{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, the direct count after an ordinary client: CA33F's, or CA35S's with a budget for probes. The client hands over its limits and its ledger,
-- and the view is made from the ledger. Whatever credit the client had, its ledger is sound (as in CA36R.After, where that part is private), so the view is
-- right and all theorems of `OfBlocks` hold (`handed-over`). `around` is the one for the limits.
module CA38H.After where

open import Kics.Base
open import Kics.Bag using (sym ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger hiding (limits)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (zeros-empty) renaming (module Around to Zero)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Client using (module Closing)
open import CA35S.Spent using (module Kept)
open import CA35S.Triples using (look-for)
open import CA36R.Right using (module For)
open import CA38G.OfBlocks using (module T ; shown-by)
open import CA38H.FromLedger
open import CA38H.OfBlocks as Count using (counting ; module Run)
open import CA38H.Skip using (module Skip)
open import CA38H.View using (View ; from-ledger)
open import CA38H.ViewRight using () renaming (module Right to Views)

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

module _ {j n : Nat} (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    N  = each tuples as
    zs = Zeros.proved way as tried
  open Closing which group joint tuples as N steps period using (opening ; spend ; client ; ledger-of ; best ; learn ; keep)
  open For j

  -- What the client leaves, with this credit and this budget for probes
  left-ledger : (credit probes : Nat) → Ledger n
  left-ledger a b = ledger (ledger-of (client (fst (spend a (opening zs b)))))

  left-limits : (credit probes : Nat) → Limits
  left-limits a b = best (client (fst (spend a (opening zs b))))

  left-view : (credit probes : Nat) → View n
  left-view a b = from-ledger (left-ledger a b)

  after : (credit probes : Nat) → List (Nat × Nat) → Run.Skipping {j} {n} (left-view credit probes)
  after a b gs = counting (left-view a b) gs (lowest (left-limits a b)) (highest (left-limits a b)) as

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      Good : Known n → Limits → Set
      Good t k = T.Sound as (ledger t) × E.Inside k (size us)

      enclosed : (t : Known n) → T.Sound as (ledger t) → E.Inside (bounds-of which group N t) (size us)
      enclosed t s = Upper.many-enclosed (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as which (ledger t) s (planned (ledger t)) us U

      checked : (t : Known n) (k : Limits) → Good t k → Good t (narrower k (bounds-of which group N t))
      checked t k (s , l , m) = s , larger-least (lowest k) (lowest (bounds-of which group N t)) (size us) l (fst i) , smaller-greatest (highest k) (highest (bounds-of which group N t)) (size us) m (snd i)
        where i = enclosed t s

      after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (learn t q) k
      after-solve t k q _ (s , i) = subst (T.Sound as) (sym (learns joint tuples as N t q)) (T.solved-sound as (ledger t) (question q) s) , i

      after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (keep t q) k
      after-probe t k q _ (s , i) =
        Record.Around.each-answer (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right all-orders as (T.Sound as) (λ l q s → T.solved-sound as l q s) t q s , i

    -- The ledger is sound and the limits are safe.
    handed-over : (a b : Nat) → T.Sound as (left-ledger a b) × E.Inside (left-limits a b) (size us)
    handed-over a b = Kept.spend-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N) Good checked after-solve after-probe a (opening zs b)
      (Keeps.next-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period Good checked steps _ _ (sound , enclosed (known (with-zeros zs (fresh N)) 0 0) sound))
      where
      sound = Zero.zeros-sound (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as zs (zeros-empty way as tried)

    view-true : (a b : Nat) → Views.True (shown-by as) (left-view a b)
    view-true a b = ledger-true as (left-ledger a b) (fst (handed-over a b))

    -- After any turns the length of the union is between the limits.
    around : (a b : Nat) (gs : List (Nat × Nat)) →
             (T.low (Skip.Skipping.count (after a b gs)) ≤ size us) × (size us ≤ T.high (Skip.Skipping.count (after a b gs)))
    around a b = Count.around as us U (left-view a b) (view-true a b) (lowest (left-limits a b)) (highest (left-limits a b)) (fst (snd (handed-over a b))) (snd (snd (handed-over a b)))

    -- If the work is done, both are the length.
    counted-right : (a b : Nat) (gs : List (Nat × Nat)) (s : Nat) → T.work (Skip.Skipping.count (after a b gs)) ≡ T.done s →
                    (T.low (Skip.Skipping.count (after a b gs)) ≡ size us) × (T.high (Skip.Skipping.count (after a b gs)) ≡ size us)
    counted-right a b = Count.counted-right as us U (left-view a b) (view-true a b) (lowest (left-limits a b)) (highest (left-limits a b)) (fst (snd (handed-over a b))) (snd (snd (handed-over a b)))

    -- CA37G pays for the same solves, and for one more for each known answer that was used.
    as-before : (a b : Nat) (gs : List (Nat × Nat)) → Count.As-before as us U (left-view a b) (view-true a b) (lowest (left-limits a b)) (highest (left-limits a b))
                  (fst (snd (handed-over a b))) (snd (snd (handed-over a b))) (after a b gs)
    as-before a b = Count.as-before as us U (left-view a b) (view-true a b) (lowest (left-limits a b)) (highest (left-limits a b)) (fst (snd (handed-over a b))) (snd (snd (handed-over a b)))
