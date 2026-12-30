{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, what computes, second part: CA35D's test as a certificate that names one question at a time. It never decides anything by
-- itself. Only CA35D's verdict tells a number, or four blocks of which each three share something. The rest is only an order
-- in which to ask.
--
--   1. The verdict is read from what is known. If it has a number or four such blocks, nothing is asked.
--   2. The pairs that it lacks. One that turns out to be empty takes away all triples and groups of four with it.
--   3. Then the groups of four neighbours, one by one. A group with a triple that is known to be empty is done, and nothing is asked for
--      it. Otherwise its first triple without an answer is asked. So four blocks that share too much are found with four triples at most.
--   4. Then the triples that only the sum needs.
--
-- The place in these lists is kept. A group that is done stays so, because an empty triple stays empty.

module CA35S.Triples where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger)
open import CA30R.Spend using (Question ; triple)
open import CA31E.Resume using (unasked)
open import CA33D.Classes using (Reading ; reading ; missing ; one-more-read ; read ; all-singles)
open import CA33F.Tail using (Known ; ledger ; plain ; worth)
open import CA34H.Cliques using (fours-in)
open import CA35D.Triples
open import CA35S.Probes using (Look ; told ; probe)

private variable
  n : Nat

data Place (n : Nat) : Set where
  start : Place n
  pairs : List (Question n) → Place n
  fours : List (Four n) → List (Question n) → Place n      -- and the triples for the sum

-- What it can tell in the end: CA35D's verdict on this very ledger, and never that something is lacking
data Told (ns : Family Nat n) (t : Known n) : Set where
  counted   : (u : Nat) → verdict ns (ledger t) ≡ number-is u → Told ns t
  open-four : (f : Four n) (fs : List (Four n)) → verdict ns (ledger t) ≡ uncovered f fs → Told ns t

-- The first question of a list without an answer, and those after it
data First (ns : Family Nat n) (t : Ledger n) : Set where
  none : First ns t
  this : (q : Question n) → unasked ns t q ≡ true → List (Question n) → First ns t

module _ (ns : Family Nat n) (t : Ledger n) where

  first-of : List (Question n) → First ns t
  first-of []       = none
  first-of (q ∷ qs) = by (unasked ns t q) refl
    where
    by : (b : Bool) → unasked ns t q ≡ b → First ns t
    by true  o = this q o qs
    by false _ = first-of qs

  private
    first-missing : (qs : List (Question n)) (q : Question n) (rs : List (Question n)) → missing (read ns t qs) ≡ q ∷ rs → unasked ns t q ≡ true
    first-missing []       q rs ()
    first-missing (p ∷ qs) q rs = by (unasked ns t p) refl
      where
      by : (b : Bool) → unasked ns t p ≡ b → missing (one-more-read ns t p (read ns t qs) b) ≡ q ∷ rs → unasked ns t q ≡ true
      by true  o e = trans (cong (unasked ns t) (sym (cong (λ { [] → p ; (r ∷ _) → r }) e))) o
      by false _ e = first-missing qs q rs e

  -- What the verdict lacks first has no answer yet.
  lacks-unasked : (q : Question n) (qs : List (Question n)) → verdict ns t ≡ lacking q qs → unasked ns t q ≡ true
  lacks-unasked q qs = by (uncovered-in ns t g) (read ns t (pairs-in g)) (read ns t (triples-in g)) (first-missing (pairs-in g)) (first-missing (triples-in g))
    where
    g = all-groups t
    its-first : (p : Question n) {ps : List (Question n)} → lacking p ps ≡ lacking q qs → unasked ns t p ≡ true → unasked ns t q ≡ true
    its-first p e o = trans (cong (unasked ns t) (sym (cong (λ { (lacking r _) → r ; _ → p }) e))) o
    by : (fs : List (Four n)) (P R : Reading n) → ((q : Question n) (rs : List (Question n)) → missing P ≡ q ∷ rs → unasked ns t q ≡ true) →
         ((q : Question n) (rs : List (Question n)) → missing R ≡ q ∷ rs → unasked ns t q ≡ true) → decided (all-singles ns) fs P R ≡ lacking q qs → unasked ns t q ≡ true
    by []      (reading _ (p ∷ ps)) (reading _ _)        h _ e = its-first p e (h p ps refl)
    by []      (reading _ [])       (reading _ (r ∷ rs)) _ h e = its-first r e (h r rs refl)
    by []      (reading _ [])       (reading _ [])       _ _ ()
    by (_ ∷ _) _                    _                    _ _ ()

  known-empty : Question n → Bool
  known-empty q = choose (unasked ns t q) false (choose (some-in ns t q) false true)

  any-empty : List (Question n) → Bool
  any-empty []       = false
  any-empty (q ∷ qs) = choose (known-empty q) true (any-empty qs)

  triples-of : Four n → List (Question n)
  triples-of (four m k j i) = triple k j i ∷ triple m j i ∷ triple m k i ∷ triple m k j ∷ []

module _ (ns : Family Nat n) (known : Known n) where
  private
    t = ledger known

  Looked : Set
  Looked = Look (worth ns) (Place n) (Told ns) known

  -- When the lists have nothing to ask: the verdict, or the first question that it still lacks
  judged : (v : Verdict n) → verdict ns t ≡ v → Looked
  judged (number-is u)    e = told (counted u e)
  judged (uncovered f fs) e = told (open-four f fs e)
  judged (lacking q qs)   e = probe (plain q) (lacks-unasked ns t q qs e) start

  sum-next : List (Question n) → Looked
  sum-next rs = by (first-of ns t rs)
    where
    by : First ns t → Looked
    by none           = judged (verdict ns t) refl
    by (this q o rs) = probe (plain q) o (fours [] rs)

  fours-next : List (Four n) → List (Question n) → Looked
  fours-next []       rs = sum-next rs
  fours-next (f ∷ fs) rs = by (any-empty ns t (triples-of ns t f))
    where
    -- All four triples share something: the verdict says so.
    open-if : First ns t → Looked
    open-if none          = judged (verdict ns t) refl
    open-if (this q o _) = probe (plain q) o (fours (f ∷ fs) rs)

    by : Bool → Looked
    by true  = fours-next fs rs
    by false = open-if (first-of ns t (triples-of ns t f))

  -- Anew, with what is known now
  planned : Looked
  planned = from (all-groups t)
    where
    from : Groups 4 (Var n) → Looked
    from g = by (verdict ns t) refl
      where
      lacks : First ns t → Looked
      lacks none           = fours-next (fours-in g) (triples-in g)
      lacks (this q o qs) = probe (plain q) o (pairs qs)

      by : (v : Verdict n) → verdict ns t ≡ v → Looked
      by (number-is u)    e = told (counted u e)
      by (uncovered f fs) e = told (open-four f fs e)
      by (lacking _ _)    _ = lacks (first-of ns t (missing (read ns t (pairs-in g))))

  look-for : Place n → Looked
  look-for start         = planned
  look-for (pairs qs)    = by (first-of ns t qs)
    where
    by : First ns t → Looked
    by none           = planned
    by (this q o qs) = probe (plain q) o (pairs qs)
  look-for (fours fs rs) = fours-next fs rs
