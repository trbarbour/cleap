{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31J, the theorems, for all questions, codes, tickets and lists of units. A batch whose code is
-- compared once gives what demands give that are checked one by one: each reply, and the ticket at the end.
-- Steps that hand units back without a look at the pieces give the same.
module CA31J.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA10C.Polynomials using (+-zero ; +-assoc)
open import CA14C.Program using (map)
open import CA29J.Ask
open import CA29J.Exact using (Claims ; Decisive ; right)
open import CA30J.Exact
open import CA30J.Tied
open import CA31J.Batch

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The replies are those of one demand each, with all units granted up to there.

points : Nat → List Nat → List Nat
points g []       = []
points g (k ∷ ks) = (g + k) ∷ points (g + k) ks

-- All that is asked of a step: it counts the units. That its reply is right is in the type.
Adds : Step → Set₁
Adds step = {A : Set} {q : Question A} (k : Nat) (s : Saved q) → granted (step k s) ≡ granted s + k

more-adds : Adds more
more-adds k s = refl

short-adds : Adds short
short-adds zero    s = sym (+-zero (granted s))
short-adds (suc k) s with decisive? (says (now s))
... | inl d = refl
... | inr _ = refl

module _ (step : Step) (adds : Adds step) where

  EACH-REPLY : {q : Question A} (ks : List Nat) (s : Saved q) → replies (each-of step ks s) ≡ map (demand q) (points (granted s) ks)
  EACH-REPLY []               s = refl
  EACH-REPLY {q = q} (k ∷ ks) s = two (trans (honest (step k s)) (cong (demand q) (adds k s)))
    (trans (EACH-REPLY ks (step k s)) (cong (λ g → map (demand q) (points g ks)) (adds k s)))
    where
    two : {x y : Reply _} {xs ys : List (Reply _)} → x ≡ y → xs ≡ ys → (x ∷ xs) ≡ (y ∷ ys)
    two refl refl = refl

  -- At the end all units are granted, and the reply is that of one demand.
  all-granted : {q : Question A} (ks : List Nat) (s : Saved q) → granted (last (each-of step ks s)) ≡ granted s + sum ks
  all-granted []       s = sym (+-zero (granted s))
  all-granted (k ∷ ks) s = trans (all-granted ks (step k s)) (trans (cong (_+ sum ks) (adds k s)) (+-assoc (granted s) k (sum ks)))

  last-reply : {q : Question A} (ks : List Nat) (s : Saved q) → now (last (each-of step ks s)) ≡ demand q (granted s + sum ks)
  last-reply {q = q} ks s = trans (honest (last (each-of step ks s))) (cong (demand q) (all-granted ks s))

-- So the short way can't be told from CA30J's.
same-replies : {q : Question A} (ks : List Nat) (s : Saved q) → replies (each-of short ks s) ≡ replies (each-of more ks s)
same-replies ks s = trans (EACH-REPLY short short-adds ks s) (sym (EACH-REPLY more more-adds ks s))

same-last : {q : Question A} (ks : List Nat) (s : Saved q) → (granted (last (each-of short ks s)) ≡ granted (last (each-of more ks s))) × (now (last (each-of short ks s)) ≡ now (last (each-of more ks s)))
same-last ks s = trans (all-granted short short-adds ks s) (sym (all-granted more more-adds ks s)) , trans (last-reply short short-adds ks s) (sym (last-reply more more-adds ks s))

------------------------------------------------------------------------
-- 2. What the replies say

Each : {X : Set} → (X → Set) → List X → Set
Each P []       = ⊤
Each P (x ∷ xs) = P x × Each P xs

-- Every verdict and all bounds on the way are right about the final number of rows that win.
all-truthful : (step : Step) {q : Question A} → Fair q → (ks : List Nat) (s : Saved q) → Each (λ r → Claims (target q) (wins-of q) (says r)) (replies (each-of step ks s))
all-truthful step fair []       s = tt
all-truthful step fair (k ∷ ks) s = truthful (step k s) fair , all-truthful step fair ks (step k s)

-- EARLY END. After a decisive reply all later ones say the same, and each hands back all units given since.
after-the-end : {q : Question A} (s : Saved q) → Decisive (says (now s)) → (ks : List Nat)
              → replies (each-of short ks s) ≡ map (λ c → reply (says (now s)) c (state (now s))) (points (credit (now s)) ks)
after-the-end s d ks = trans (same-replies ks s) (go ks s d (says (now s)) (state (now s)) (credit (now s)) refl)
  where
  go : {q : Question _} (ks : List Nat) (s : Saved q) → Decisive (says (now s)) → (v : Verdict) (xs : _) (c : Nat) → now s ≡ reply v c xs
     → replies (each-of more ks s) ≡ map (λ c → reply v c xs) (points c ks)
  go []       s d v xs c e = refl
  go (k ∷ ks) s d v xs c e = two next (go ks (more k s) (subst (λ r → Decisive (says r)) (sym (survives s d k)) d) v xs (c + k) next)
    where
    next : now (more k s) ≡ reply v (c + k) xs
    next = trans (survives s d k) (cong (λ r → reply (says r) (credit r + k) (state r)) e)
    two : {x y : Reply _} {zs ys : List (Reply _)} → x ≡ y → zs ≡ ys → (x ∷ zs) ≡ (y ∷ ys)
    two refl refl = refl

-- Two batches are one.
two-batches : (step : Step) {q : Question A} (js ks : List Nat) (s : Saved q)
            → each-of step (js ++ ks) s ≡ run (replies (each-of step js s) ++ replies (each-of step ks (last (each-of step js s)))) (last (each-of step ks (last (each-of step js s))))
two-batches step []       ks s = refl
two-batches step (j ∷ js) ks s = cong (noted (now (step j s))) (two-batches step js ks (step j s))

------------------------------------------------------------------------
-- 3. One comparison of the code is enough.

private
  is-true : (t : Bool) → (t ≡ true) ⊎ (t ≡ false)
  is-true true  = inl refl
  is-true false = inr refl

module Once {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Safe means
  open Batches means

  own-code : (step : Step) (ks : List Nat) (T : Ticket) → batch step (code T) ks T ≡ just (onto T (each-of step ks (held T)))
  own-code step ks T = cong (λ t → batchC t step ks T) (same-itself (code T))

  -- ANOTHER CODE IS REFUSED, whatever is demanded. The units and the ticket's reply aren't looked at.
  batch-refuses : (step : Step) (c : Code) (ks : List Nat) (T : Ticket) → (code T ≡ c → ⊥) → batch step c ks T ≡ nothing
  batch-refuses step c ks T no = by (is-true (same-code (code T) c))
    where
    by : (same-code (code T) c ≡ true) ⊎ (same-code (code T) c ≡ false) → batch step c ks T ≡ nothing
    by (inl e) = ⊥-elim (no (same-means (code T) c e))
    by (inr e) = cong (λ t → batchC t step ks T) e

  private
    then-rest : Code → List Nat → Maybe Ticket → Maybe Served
    then-rest c ks nothing  = nothing
    then-rest c ks (just T) = noting (reply-of T) (one-by-one c ks T)

    unfolded : (c : Code) (k : Nat) (ks : List Nat) (T : Ticket) → one-by-one c (k ∷ ks) T ≡ then-rest c ks (resume c k T)
    unfolded c k ks T with resume c k T
    ... | nothing = refl
    ... | just _  = refl

  -- With the ticket's own code: the same replies and the very same ticket.
  once-is-enough : (ks : List Nat) (T : Ticket) → batch more (code T) ks T ≡ one-by-one (code T) ks T
  once-is-enough ks T = trans (own-code more ks T) (sym (go ks T))
    where
    go : (ks : List Nat) (T : Ticket) → one-by-one (code T) ks T ≡ just (onto T (each-of more ks (held T)))
    go []       T = refl
    go (k ∷ ks) T = trans (unfolded (code T) k ks T) (trans (cong (then-rest (code T) ks) (goes-on k T)) (cong (noting (now (more k (held T)))) (go ks (ticket (code T) (about T) (coded T) (more k (held T))))))

  -- With any code, if there is a demand at all
  as-one-by-one : (c : Code) (k : Nat) (ks : List Nat) (T : Ticket) → batch more c (k ∷ ks) T ≡ one-by-one c (k ∷ ks) T
  as-one-by-one c k ks T = by (is-true (same-code (code T) c))
    where
    by : (same-code (code T) c ≡ true) ⊎ (same-code (code T) c ≡ false) → batch more c (k ∷ ks) T ≡ one-by-one c (k ∷ ks) T
    by (inl e) = subst (λ c → batch more c (k ∷ ks) T ≡ one-by-one c (k ∷ ks) T) (same-means (code T) c e) (once-is-enough (k ∷ ks) T)
    by (inr e) = trans (cong (λ t → batchC t more (k ∷ ks) T) e) (sym (trans (unfolded c k ks T) (cong (then-rest c ks) (cong (λ t → resumeC t k T) e))))

  -- WITHOUT A DEMAND THEY DIFFER: checked one by one, nobody looks at the code.
  no-demand : (step : Step) (c : Code) (T : Ticket) → (code T ≡ c → ⊥) → (batch step c [] T ≡ nothing) × (one-by-one c [] T ≡ just (served [] T))
  no-demand step c T no = batch-refuses step c [] T no , refl
