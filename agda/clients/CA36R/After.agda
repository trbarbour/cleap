{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36R, after an ordinary client: CA33F's, or CA35S's with a budget for probes. Its ledger is sound and its limits are safe, whatever
-- credit it had. So the count may go on from there, and the number of the union is between the limits after any turns (`around`). What the client
-- paid is in its ledger. So no question is paid by both, and none twice (`nothing-twice`).
module CA36R.After where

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
open import CA30R.Spend using (Question)
open import CA31E.Once using (Has ; NoneLike ; AllUnlike)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (AllHave ; zeros-empty) renaming (module Around to Zero)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA34K.Key using (alike-same-key)
open import CA34K.Once using (Each ; Different)
open import CA34K.Right using (SameKey ; the-law)
open import CA35K.Record as Record using (all-orders ; keep-has ; keep-keeps)
open import CA35S.Client using (module Closing)
open import CA35S.Spent using (module Kept ; spend-good ; good ; no-two ; settled)
open import CA35S.Triples using (look-for)
open import CA36F.Batch using (Plan ; Four)
open import CA36R.Client using (State ; limits ; module Turns) renaming (paid to paid-in)
open import CA36R.Once using (threes-once)
open import CA36R.Right using (module For ; safe)

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

-- The questions without what the client knows beside them
each-question : List (Asked n) → List (Question n)
each-question []       = []
each-question (q ∷ qs) = question q ∷ each-question qs

private
  -- The client compares the keys of two questions, and CA31E their members.
  none-like : (q : Asked n) (ps : List (Asked n)) → Each (λ p → SameKey q p → ⊥) ps → NoneLike (question q) (each-question ps)
  none-like q []       _        = tt
  none-like q (p ∷ ps) (h , hs) = (λ a → h (alike-same-key (question q) (question p) a)) , none-like q ps hs

  all-unlike : (qs : List (Asked n)) → Different (λ earlier later → SameKey later earlier) qs → AllUnlike (each-question qs)
  all-unlike []       _        = tt
  all-unlike (q ∷ qs) (h , hs) = none-like q qs h , all-unlike qs hs

module _ {j n : Nat} (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    N  = each tuples as
    zs = Zeros.proved way as tried
  open Closing which group joint tuples as N steps period using (opening ; spend ; client ; ledger-of ; best ; learn ; keep ; paid)
  open For j

  module _ (how : List (Four n) → Plan n) where
    open Turns how as N using (turns) renaming (begin to begin₄)

    -- Credit and a budget for probes, and then turns with budgets of their own
    after : (credit probes : Nat) → List (Nat × Nat) → State n
    after a b gs = from (fst (spend a (opening zs b)))
      where
      from : _ → State n
      from s = turns gs (begin₄ (ledger (ledger-of (client s))) (best (client s)) (each-question (paid s)))

    private
      have : (t : Ledger n) (qs : List (Asked n)) → Each (λ q → Has t (question q)) qs → AllHave joint tuples as N t (each-question qs)
      have t []       _        = tt
      have t (q ∷ qs) (h , hs) = h , have t qs hs

    -- Of all pairs and triples that are paid, by the client and in the turns, no two have the same members.
    nothing-twice : (a b : Nat) (gs : List (Nat × Nat)) → AllUnlike (paid-in (after a b gs))
    nothing-twice a b gs = threes-once how as N _ _ _ (have _ _ (settled kept)) (all-unlike _ (no-two kept)) gs
      where
      kept = spend-good (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N) (the-law joint tuples as N)
        (λ t q → keep-has all-orders joint tuples as N t q) (λ t q p → keep-keeps all-orders joint tuples as N t q (question p)) a (opening zs b) (good tt tt)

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

      kept : (a b : Nat) → let c = client (fst (spend a (opening zs b))) in Good (ledger-of c) (best c)
      kept a b = Kept.spend-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N) Good checked after-solve after-probe a (opening zs b)
        (Keeps.next-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period Good checked steps _ _ (sound , enclosed (known (with-zeros zs (fresh N)) 0 0) sound))
        where
        sound = Zero.zeros-sound (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as zs (zeros-empty way as tried)

    around : (how : List (Four n) → Plan n) (a b : Nat) (gs : List (Nat × Nat)) → E.Inside (limits (after how a b gs)) (size us)
    around how a b gs = safe how as us U _ (fst (kept a b)) _ (snd (kept a b)) _ gs
