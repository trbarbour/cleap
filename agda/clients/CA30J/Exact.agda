{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30J, the theorems. Any parts are one demand. A decisive reply survives each part, and the
-- further units are handed back. At the desk a ticket goes on under its own code only, and then
-- replies as one demand does.
module CA30J.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; status ; search)
open import CA10C.Polynomials using (+-zero ; +-assoc)
open import CA14C.Program using (Keys)
open import CA14C.Project using (size)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Partition using (Asks-only)
open import CA22B.Text using (same-number ; itself)
open import CA23F.Interval using (exactly ; _to_)
open import CA23F.Truth using (final)
open import CA25D.Direct using (starts)
open import CA28F.Inspect
open import CA29J.Ask
open import CA29J.Exact
open import CA30J.Tied

private variable
  A : Set

-- The plan asks for requested or decided keys only, as in CA25D.
Fair : Question A → Set
Fair q = Asks-only (width q) (keys q) (given q) (plan q)

-- How many rows win in the end
wins-of : Question A → Nat
wins-of q = final (width q) (keys q) (given q) (plan q)

------------------------------------------------------------------------
-- 1. Split credit

sum : List Nat → Nat
sum []       = 0
sum (k ∷ ks) = k + sum ks

granted-is : {q : Question A} (ks : List Nat) (s : Saved q) → granted (parts ks s) ≡ granted s + sum ks
granted-is []       s = sym (+-zero (granted s))
granted-is (k ∷ ks) s = trans (granted-is ks (more k s)) (+-assoc (granted s) k (sum ks))

-- ANY PARTS ARE ONE DEMAND: verdict, units left and pieces.
split-credit : (q : Question A) (k : Nat) (ks : List Nat) → now (parts ks (begin q k)) ≡ demand q (k + sum ks)
split-credit q k ks = trans (honest (parts ks (begin q k))) (cong (demand q) (granted-is ks (begin q k)))

-- The reply depends on the units granted and not on the parts.
one-reply : {q : Question A} (s t : Saved q) → granted s ≡ granted t → now s ≡ now t
one-reply {q = q} s t e = trans (honest s) (trans (cong (demand q) e) (sym (honest t)))

------------------------------------------------------------------------
-- 2. What a saved reply says

module _ {q : Question A} (s : Saved q) where

  private
    T = traced (width q) (keys q) (order q) (target q) (granted s) (pieces (width q) (keys q) (fuel q) (given q) (plan q))

    verdict-now : says (now s) ≡ verdict (target q) (total (state (now s)))
    verdict-now = subst (λ r → says r ≡ verdict (target q) (total (state r))) (sym (honest s)) (Traced.verdict-is T)

  -- The verdict is right about the final number.
  truthful : Fair q → Claims (target q) (wins-of q) (says (now s))
  truthful fair = subst (λ r → Claims (target q) (wins-of q) (says r)) (sym (honest s)) (right (width q) (keys q) (given q) (plan q) fair (order q) (target q) (granted s) (fuel q))

  -- A DECISIVE REPLY SURVIVES. More units change nothing and are handed back.
  survives : Decisive (says (now s)) → (k : Nat) → now (more k s) ≡ reply (says (now s)) (credit (now s) + k) (state (now s))
  survives d k = trans (at-once (width q) (keys q) (order q) (target q) (credit (now s) + k) (state (now s)) (subst Decisive verdict-now d)) (cong (λ v → reply v (credit (now s) + k) (state (now s))) (sym verdict-now))

  -- Units used and units left are the units granted, with each used unit making one piece more.
  all-accounted : size (state (now s)) + credit (now s) ≡ size (pieces (width q) (keys q) (fuel q) (given q) (plan q)) + granted s
  all-accounted = subst (λ r → size (state r) + credit r ≡ size start + granted s) (sym (honest s)) (work (width q) (keys q) (order q) (target q) (granted s) start)
    where start = pieces (width q) (keys q) (fuel q) (given q) (plan q)

-- A decisive reply survives any number of parts.
survives-all : {q : Question A} (s : Saved q) → Decisive (says (now s)) → (ks : List Nat) → now (parts ks s) ≡ reply (says (now s)) (credit (now s) + sum ks) (state (now s))
survives-all s d []       = cong (λ c → reply (says (now s)) c (state (now s))) (sym (+-zero (credit (now s))))
survives-all s d (k ∷ ks) = trans (survives-all (more k s) (subst (λ r → Decisive (says r)) (sym now-is) d) ks)
  (trans (cong (λ r → reply (says r) (credit r + sum ks) (state r)) now-is) (cong (λ c → reply (says (now s)) c (state (now s))) (+-assoc (credit (now s)) k (sum ks))))
  where now-is = survives s d k

-- The status is the bounded search's, whatever was looked at.
status-is : (q : Question A) → Fair q → says-of q ≡ status (search (fuel q) (given q) (tree (plan q)))
status-is q fair = same-status (width q) (keys q) (given q) (plan q) fair (order q) (target q) (fuel q)

------------------------------------------------------------------------
-- 3. Codes

same-means : (c d : Code) → same-code c d ≡ true → c ≡ d
same-means []       []       e = refl
same-means (a ∷ as) (b ∷ bs) e = by (a == b) refl e
  where
  by : (t : Bool) → (a == b) ≡ t → same-if t as bs ≡ true → (a ∷ as) ≡ (b ∷ bs)
  by true h e = trans (cong (_∷ as) (same-number a b h)) (cong (b ∷_) (same-means as bs e))
same-means []       (_ ∷ _) ()
same-means (_ ∷ _)  []      ()

same-itself : (c : Code) → same-code c c ≡ true
same-itself []       = refl
same-itself (a ∷ as) = trans (cong (λ t → same-if t as as) (itself a)) (same-itself as)

private
  from-just : A → Maybe A → A
  from-just a nothing  = a
  from-just a (just b) = b

  -- One of the two sides
  is-true : (t : Bool) → (t ≡ true) ⊎ (t ≡ false)
  is-true true  = inl refl
  is-true false = inr refl

module Safe {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means

  -- ANOTHER CODE IS REFUSED, whatever the ticket's reply is.
  refuses : (c : Code) (k : Nat) (T : Ticket) → (code T ≡ c → ⊥) → resume c k T ≡ nothing
  refuses c k T no = by (is-true (same-code (code T) c))
    where
    by : (same-code (code T) c ≡ true) ⊎ (same-code (code T) c ≡ false) → resume c k T ≡ nothing
    by (inl e) = ⊥-elim (no (same-means (code T) c e))
    by (inr e) = cong (λ t → resumeC t k T) e

  -- Its own code goes on, about the same question and with the units added.
  goes-on : (k : Nat) (T : Ticket) → resume (code T) k T ≡ just (ticket (code T) (about T) (coded T) (more k (held T)))
  goes-on k T = cong (λ t → resumeC t k T) (same-itself (code T))

  -- A ticket's question is the one that its code means.
  its-question : (T U : Ticket) → code T ≡ code U → about T ≡ about U
  its-question T U e = cong (from-just (about T)) (trans (sym (coded T)) (trans (cong means e) (coded U)))

  -- If a demand for the code c is granted, the reply is the one of the question that c means.
  granted-right : (c : Code) (k : Nat) (T : Ticket) (q : Question A) → means c ≡ just q → code T ≡ c → now (more k (held T)) ≡ demand q (granted (held T) + k)
  granted-right c k T q e h = trans (honest (more k (held T))) (cong (λ q → demand q (granted (held T) + k)) (cong (from-just (about T)) (trans (sym (coded T)) (trans (cong means h) e))))

  replied : Maybe Ticket → Maybe (Reply A)
  replied nothing  = nothing
  replied (just T) = just (reply-of T)

  then-more : Code → Nat → Maybe Ticket → Maybe Ticket
  then-more c k nothing  = nothing
  then-more c k (just T) = resume c k T

  -- AT THE DESK, TWO DEMANDS FOR ONE CODE ARE ONE.
  at-the-desk : (c : Code) (j k : Nat) → replied (then-more c k (issue c j)) ≡ replied (issue c (j + k))
  at-the-desk c j k = by (means c) refl
    where
    by : (m : Maybe (Question A)) (e : means c ≡ m) → replied (then-more c k (issued c m e j)) ≡ replied (issued c m e (j + k))
    by nothing  e = refl
    by (just q) e = trans (cong replied (goes-on k (ticket c q e (begin q j)))) (cong just (honest (more k (begin q j))))

  -- A second demand for another code gets nothing.
  no-crossing : (c d : Code) (j k : Nat) → (c ≡ d → ⊥) → then-more d k (issue c j) ≡ nothing
  no-crossing c d j k no = by (means c) refl
    where
    by : (m : Maybe (Question A)) (e : means c ≡ m) → then-more d k (issued c m e j) ≡ nothing
    by nothing  e = refl
    by (just q) e = refuses d k (ticket c q e (begin q j)) no
