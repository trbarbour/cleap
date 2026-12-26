{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20K, when a checkpoint of the search by rounds can be replayed by another reader.
-- A reader has states of its own, and nothing is said of them. The one hypothesis is that
-- it gives the reference's replies, answers and status, to every list of requests from the
-- beginning (`Faithful`). Then the replay of a checkpoint leaves it where all later replies
-- are those of the history (`ported`), and its own history can be replayed on the
-- reference (`back`). Every idle reader for which that holds is faithful (`only-if`).
module CA20K.Readers where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11J.Rounds
open import CA19J.Marks using (Checkpoint; checkpoint; restored; from-limit_after_; _having-spent_)
open import CA19J.Runs using (spent)

private variable
  A : Set

------------------------------------------------------------------------
-- Readers

record Reader (A : Set) : Set₁ where
  field
    Held     : Set
    begin    : Held
    reply    : Request → Held → List A × Held
    state-at : Held → Status
open Reader public

-- CA11J.Rounds, on a tree. This is the reference: a checkpoint has its numbers.
reference : Nat → Tree A → Reader A
reference {A = A} first t = record { Held = Session A ; begin = by-rounds first t ; reply = more ; state-at = state-of }

module _ (R : Reader A) where

  -- The state after some requests, and each reply with the status after it.
  held-after : List Request → Held R → Held R
  held-after []       x = x
  held-after (r ∷ rs) x = held-after rs (snd (reply R r x))

  replies-of : List Request → Held R → List (Outcome A)
  replies-of []       x = []
  replies-of (r ∷ rs) x = outcome (fst (reply R r x)) (state-at R (snd (reply R r x))) ∷ replies-of rs (snd (reply R r x))

  private
    one-then-other : (rs qs : List Request) (x : Held R) → replies-of (rs ++ qs) x ≡ replies-of rs x ++ replies-of qs (held-after rs x)
    one-then-other []       qs x = refl
    one-then-other (r ∷ rs) qs x = cong (outcome (fst (reply R r x)) (state-at R (snd (reply R r x))) ∷_) (one-then-other rs qs (snd (reply R r x)))

  drop-first : (rs qs : List Request) (x : Held R) → Σ (List (Outcome A)) λ before → (replies-of (rs ++ qs) x ≡ before ++ replies-of qs (held-after rs x)) × (length before ≡ length rs)
  drop-first rs qs x = replies-of rs x , (one-then-other rs qs x , as-many rs x)
    where
    as-many : (rs : List Request) (x : Held R) → length (replies-of rs x) ≡ length rs
    as-many []       x = refl
    as-many (r ∷ rs) x = cong suc (as-many rs (snd (reply R r x)))

-- What the reference holds after a history, as CA11J has it.
after-serve : (first : Nat) (t : Tree A) (rs : List Request) (x : Session A) → held-after (reference first t) rs x ≡ snd (serve rs x)
after-serve first t []       x = refl
after-serve first t (r ∷ rs) x = after-serve first t rs (snd (more r x))

private
  same-rest : {B : Set} (as cs : List B) {bs ds : List B} → length as ≡ length cs → as ++ bs ≡ cs ++ ds → bs ≡ ds
  same-rest []       []       l e = e
  same-rest []       (_ ∷ _)  () e
  same-rest (_ ∷ _)  []       () e
  same-rest (a ∷ as) (c ∷ cs) l e = same-rest as cs (cong less l) (cong rest e)
    where
    less : Nat → Nat
    less zero    = zero
    less (suc n) = n
    rest : List _ → List _
    rest []       = []
    rest (_ ∷ xs) = xs

------------------------------------------------------------------------
-- A reader that gives the reference's replies

-- The one public request that a checkpoint is replayed with (CA19J).
request : {t : Tree A} → Checkpoint t → Request
request ((from-limit _ after n) having-spent T) = suc n answers-within T

module _ (R : Reader A) (first : Nat) (t : Tree A) where

  private
    L = reference first t

  Faithful : Set
  Faithful = (rs : List Request) → replies-of R rs (begin R) ≡ replies-of L rs (begin L)

  -- From the beginning this is assumed. After any history it follows.
  later : Faithful → (rs qs : List Request) → replies-of R qs (held-after R rs (begin R)) ≡ replies-of L qs (held-after L rs (begin L))
  later h rs qs =
    let as , a , n = drop-first R rs qs (begin R)
        cs , c , m = drop-first L rs qs (begin L)
    in same-rest as cs (trans n (sym m)) (trans (sym a) (trans (h (rs ++ qs)) c))

  -- The state in which the replay of a history's checkpoint leaves the reader.
  replayed : List Request → Held R
  replayed rs = held-after R (request (checkpoint first t rs) ∷ []) (begin R)

  private
    as-served : (rs : List Request) → held-after L (request (checkpoint first t rs) ∷ []) (begin L) ≡ held-after L rs (begin L)
    as-served rs = trans (cong snd (restored first t rs)) (sym (after-serve first t rs (begin L)))

  -- A history of the reference goes on in the reader.
  ported : Faithful → (rs qs : List Request) → replies-of R qs (replayed rs) ≡ replies-of L qs (held-after L rs (begin L))
  ported h rs qs = trans (later h (request (checkpoint first t rs) ∷ []) qs) (cong (replies-of L qs) (as-served rs))

  -- The replay itself hands over all that was delivered, with the status.
  ported-page : Faithful → (rs : List Request) → replies-of R (request (checkpoint first t rs) ∷ []) (begin R)
              ≡ outcome (fst (serve rs (by-rounds first t))) (state-of (snd (serve rs (by-rounds first t)))) ∷ []
  ported-page h rs = trans (h (request (checkpoint first t rs) ∷ [])) (cong (λ r → outcome (fst r) (state-of (snd r)) ∷ []) (restored first t rs))

  -- A history of the reader goes on in the reference, and in the reader begun again. Its
  -- checkpoint has the reference's numbers for the same requests.
  back : Faithful → (rs qs : List Request) → replies-of L qs (held-after L (request (checkpoint first t rs) ∷ []) (begin L)) ≡ replies-of R qs (held-after R rs (begin R))
  back h rs qs = trans (cong (replies-of L qs) (as-served rs)) (sym (later h rs qs))

  again : Faithful → (rs qs : List Request) → replies-of R qs (replayed rs) ≡ replies-of R qs (held-after R rs (begin R))
  again h rs qs = trans (ported h rs qs) (sym (later h rs qs))

  -- The hypothesis can't be weaker, for a reader that does nothing with quota 0.
  only-if : ((k : Nat) (x : Held R) → snd (reply R (k answers-within 0) x) ≡ x) → ((rs qs : List Request) → replies-of R qs (replayed rs) ≡ replies-of L qs (held-after L rs (begin L))) → Faithful
  only-if idle h rs = trans (cong (replies-of R rs) (sym (idle 1 (begin R)))) (h [] rs)
