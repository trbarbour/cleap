{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E, theorems about the parts, for any members and any numbers. It doesn't matter how
-- the solves are divided: the whole client and what is left are the same. More solves only make
-- the limits narrower. What is paid is what was solved. If anything is left, the client is done.
-- With the checkpoints between the rounds only, the solves are CA30R's own ones.
module CA31E.Splits where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-fits ; Means ; tested ; +-assoc ; +-zero)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family)
open import CA30R.Ledger
open import CA30R.Spend hiding (module Blocks)
open import CA31E.Resume

private variable
  n : Nat

sum : List Nat → Nat
sum []       = 0
sum (a ∷ as) = a + sum as

-- The second limits are within the first ones.
_⊒_ : Limits → Limits → Set
k ⊒ k′ = (lowest k ≤ lowest k′) × (highest k′ ≤ highest k)

⊒-refl : (k : Limits) → k ⊒ k
⊒-refl k = ≤-refl (lowest k) , ≤-refl (highest k)

⊒-trans : (k l m : Limits) → k ⊒ l → l ⊒ m → k ⊒ m
⊒-trans k l m (a , b) (c , d) = ≤-trans (lowest k) (lowest l) (lowest m) a c , ≤-trans (highest m) (highest l) (highest k) d b

private
  larger-first : (m n : Nat) → m ≤ larger m n
  larger-first m n = by (m ≤ᵇ n) (tested m n)
    where
    by : (b : Bool) → Means m n b → m ≤ choose b n m
    by true  p = p
    by false _ = ≤-refl m

  none-left : {A : Set} {a : Nat} → zero ≡ suc a → A
  none-left ()

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  open Solve meet number xs ns

  narrower-is : (k k′ : Limits) → k ⊒ narrower k k′
  narrower-is (from-to l h) (from-to l′ h′) = larger-first l l′ , fst (smaller-fits h h′ (smaller h h′) (≤-refl (smaller h h′)))

  module _ (ask : Ledger n → Question n → Bool) (period : Maybe Nat) where

    open Client meet number xs ns ask period

    --------------------------------------------------------------------
    -- 1. What a checkpoint and a solve keep, every client keeps.

    module Keeps (Q : Ledger n → Limits → Set) (checked : (t : Ledger n) (k : Limits) → Q t k → Q t (narrower k (limits ns t))) where

      Holds : Client → Set
      Holds c = Q (ledger-of c) (best c)

      mutual
        next-keeps : (rs : List Round) (t : Ledger n) (k : Limits) → Q t k → Holds (next rs t k)
        next-keeps rs t k = next-if-keeps rs t k (meets k) refl

        next-if-keeps : (rs : List Round) (t : Ledger n) (k : Limits) (b : Bool) (u : meets k ≡ b) → Q t k → Holds (next-if rs t k b u)
        next-if-keeps rs       t k true  _ p = p
        next-if-keeps []       t k false _ p = p
        next-if-keeps (r ∷ rs) t k false u p = go-keeps rs (questions ns r t) t k period u p

        go-keeps : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → Q t k → Holds (go rs qs t k d u)
        go-keeps rs []       t k d u p = next-keeps rs t (narrower k (limits ns t)) (checked t k p)
        go-keeps rs (q ∷ qs) t k d u p = go-if-keeps rs q qs t k d u (ask t q) refl p

        go-if-keeps : (rs : List Round) (q : Question n) (qs : List (Question n)) (t : Ledger n) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false)
                      (b : Bool) (o : ask t q ≡ b) → Q t k → Holds (go-if rs q qs t k d u b o)
        go-if-keeps rs q qs t k d u true  _ p = p
        go-if-keeps rs q qs t k d u false _ p = go-keeps rs qs t k d u p

      check-keeps : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k : Limits) (b : Bool) (u : meets k ≡ b) → Q t k → Holds (check-if rs qs t k b u)
      check-keeps rs qs t k true  _ p = p
      check-keeps rs qs t k false u p = go-keeps rs qs t k period u p

      onward-keeps : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → Q t k → Holds (onward rs qs t k d u)
      onward-keeps rs qs t k nothing        u p = go-keeps rs qs t k nothing u p
      onward-keeps rs qs t k (just (suc d)) u p = go-keeps rs qs t k (just d) u p
      onward-keeps rs qs t k (just zero)    u p = check-keeps rs qs t (narrower k (limits ns t)) (meets (narrower k (limits ns t))) refl (checked t k p)

      module _ (answered : (t : Ledger n) (k : Limits) (q : Question n) → ask t q ≡ true → Q t k → Q (solved t q) k) where

        resume-keeps : (a : Nat) (c : Client) → Holds c → Holds (fst (resume a c))
        resume-keeps a       (done _ _)                 p = p
        resume-keeps zero    (waiting _ _ _ _ _ _ _ _)  p = p
        resume-keeps (suc a) (waiting t k d q qs rs u o) p = resume-keeps a (onward rs qs (solved t q) k d u) (onward-keeps rs qs (solved t q) k d u (answered t k q o p))

        add-all-keeps : (as : List Nat) (w : Account) → Holds (fst w) → Holds (fst (add-all as w))
        add-all-keeps []       w          p = p
        add-all-keeps (a ∷ as) (c , left) p = add-all-keeps as (resume (left + a) c) (resume-keeps (left + a) c p)

    --------------------------------------------------------------------
    -- 2. The division into parts doesn't matter: the whole client is the same, and what is left.

    two-parts : (a b : Nat) (c : Client) → resume (a + b) c ≡ add b (resume a c)
    two-parts a       b (done _ _)                 = refl
    two-parts zero    b (waiting _ _ _ _ _ _ _ _)  = refl
    two-parts (suc a) b (waiting t k d q qs rs u _) = two-parts a b (onward rs qs (solved t q) k d u)

    parts-don't-matter : (as : List Nat) (c : Client) → add-all as (c , 0) ≡ resume (sum as) c
    parts-don't-matter as c = trans (cong (add-all as) (sym (nothing-given c))) (from 0 as)
      where
      nothing-given : (c : Client) → resume 0 c ≡ (c , 0)
      nothing-given (done _ _)                 = refl
      nothing-given (waiting _ _ _ _ _ _ _ _)  = refl
      from : (a : Nat) (as : List Nat) → add-all as (resume a c) ≡ resume (a + sum as) c
      from a []       = cong (λ b → resume b c) (sym (+-zero a))
      from a (b ∷ as) = trans (cong (add-all as) (sym (two-parts a b c))) (trans (from (a + b) as) (cong (λ e → resume e c) (+-assoc a b (sum as))))

    same-total : (as bs : List Nat) → sum as ≡ sum bs → add-all as (opened , 0) ≡ add-all bs (opened , 0)
    same-total as bs e = trans (parts-don't-matter as opened) (trans (cong (λ a → resume a opened) e) (sym (parts-don't-matter bs opened)))

    --------------------------------------------------------------------
    -- 3. More solves only narrow the best limits.

    nested : (a : Nat) (c : Client) → best c ⊒ best (fst (resume a c))
    nested a c = Keeps.resume-keeps (λ _ k → best c ⊒ k) (λ t k p → ⊒-trans (best c) k (narrower k (limits ns t)) p (narrower-is k (limits ns t))) (λ _ _ _ _ p → p) a c (⊒-refl (best c))

    -- What is shown for the ledger of the moment is within the best limits.
    now-is : (c : Client) → best c ⊒ now c
    now-is c = narrower-is (best c) (limits ns (ledger-of c))

    --------------------------------------------------------------------
    -- 4. What is paid

    bill : Nat → Client → List (Question n)
    bill a       (done _ _)                 = []
    bill zero    (waiting _ _ _ _ _ _ _ _)  = []
    bill (suc a) (waiting t k d q qs rs u _) = q ∷ bill a (onward rs qs (solved t q) k d u)

    paid-and-left : (a : Nat) (c : Client) → size (bill a c) + snd (resume a c) ≡ a
    paid-and-left a       (done _ _)                 = refl
    paid-and-left zero    (waiting _ _ _ _ _ _ _ _)  = refl
    paid-and-left (suc a) (waiting t k d q qs rs u _) = cong suc (paid-and-left a (onward rs qs (solved t q) k d u))

    answers : List (Question n) → Ledger n → Ledger n
    answers []       t = t
    answers (q ∷ qs) t = answers qs (solved t q)

    onward-ledger : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → ledger-of (onward rs qs t k d u) ≡ t
    onward-ledger rs qs t k d u = Keeps.onward-keeps (λ t′ _ → t′ ≡ t) (λ _ _ p → p) rs qs t k d u refl

    -- The ledger has the answers that were paid, and no others.
    ledger-is : (a : Nat) (c : Client) → ledger-of (fst (resume a c)) ≡ answers (bill a c) (ledger-of c)
    ledger-is a       (done _ _)                 = refl
    ledger-is zero    (waiting _ _ _ _ _ _ _ _)  = refl
    ledger-is (suc a) (waiting t k d q qs rs u _) = trans (ledger-is a c) (cong (answers (bill a c)) (onward-ledger rs qs (solved t q) k d u))
      where
      c = onward rs qs (solved t q) k d u

    --------------------------------------------------------------------
    -- 5. A client that is done takes nothing more. That is so if the best limits meet, and also if
    -- anything is left.

    Done : Client → Set
    Done c = (a : Nat) → resume a c ≡ (c , a)

    done-if-known : (c : Client) → meets (best c) ≡ true → Done c
    done-if-known (done _ _)                 m a = refl
    done-if-known (waiting _ _ _ _ _ _ u _) m a = ⊥-elim (differ (trans (sym u) m))
      where
      differ : false ≡ true → ⊥
      differ ()

    done-if-left : (a l : Nat) (c : Client) → snd (resume a c) ≡ suc l → Done (fst (resume a c))
    done-if-left a       l (done _ _)                 e b = refl
    done-if-left zero    l (waiting _ _ _ _ _ _ _ _)  e   = none-left e
    done-if-left (suc a) l (waiting t k d q qs rs u _) e   = done-if-left a l (onward rs qs (solved t q) k d u) e

  ----------------------------------------------------------------------
  -- 6. With checkpoints between the rounds only, the ledger is CA30R's for every number of solves,
  -- if the test is CA30R's. If CA30R has anything left, everything is the same.

  module SameAsCA30R where

    open Client meet number xs ns (open-question ns) nothing

    -- `go` and `next` don't depend on how the test was made.
    private
      go-is : (rs : List Round) (q : Question n) (qs : List (Question n)) (t : Ledger n) (k : Limits) (u : meets k ≡ false)
              (b : Bool) (o : open-question ns t q ≡ b) → go rs (q ∷ qs) t k nothing u ≡ go-if rs q qs t k nothing u b o
      go-is rs q qs t k u b refl = refl

      next-is : (rs : List Round) (t : Ledger n) (k : Limits) (b : Bool) (u : meets k ≡ b) → next rs t k ≡ next-if rs t k b u
      next-is rs t k b refl = refl

      spend-is : (q : Question n) (qs : List (Question n)) (a : Nat) (t : Ledger n) (b : Bool) → open-question ns t q ≡ b →
                 spend (q ∷ qs) (state (suc a) t) ≡ choose b (spend qs (state a (solved t q))) (spend qs (state (suc a) t))
      spend-is q qs a t b o with open-question ns t q
      ... | true  = cong (λ b → choose b (spend qs (state a (solved t q))) (spend qs (state (suc a) t))) o
      ... | false = cong (λ b → choose b (spend qs (state a (solved t q))) (spend qs (state (suc a) t))) o

      stuck : (qs : List (Question n)) (t : Ledger n) → spend qs (state 0 t) ≡ state 0 t
      stuck []       t = refl
      stuck (q ∷ qs) t = refl

    ended : List Round → Limits → State n → Client
    ended rs k s = next rs (ledger s) (narrower k (limits ns (ledger s)))

    -- One round: either something is left, and both go on in the same way, or the ledgers are equal.
    Alike : Account → State n → List Round → Limits → Set
    Alike w (state zero    t) rs k = (ledger-of (fst w) ≡ t) × (snd w ≡ 0)
    Alike w (state (suc a) t) rs k = w ≡ resume (suc a) (ended rs k (state (suc a) t))

    zero-given : (c : Client) (t : Ledger n) → ledger-of c ≡ t → (ledger-of (fst (resume 0 c)) ≡ t) × (snd (resume 0 c) ≡ 0)
    zero-given (done _ _)                t e = e , refl
    zero-given (waiting _ _ _ _ _ _ _ _) t e = e , refl

    go-ledger : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k : Limits) (u : meets k ≡ false) → ledger-of (go rs qs t k nothing u) ≡ t
    go-ledger rs qs t k u = Keeps.go-keeps (open-question ns) nothing (λ t′ _ → t′ ≡ t) (λ _ _ p → p) rs qs t k nothing u refl

    one-round : (rs : List Round) (qs : List (Question n)) (a : Nat) (t : Ledger n) (k : Limits) (u : meets k ≡ false) →
                Alike (resume a (go rs qs t k nothing u)) (spend qs (state a t)) rs k
    one-round rs qs       zero    t k u = subst (λ s → Alike (resume 0 (go rs qs t k nothing u)) s rs k) (sym (stuck qs t)) (zero-given (go rs qs t k nothing u) t (go-ledger rs qs t k u))
    one-round rs []       (suc a) t k u = refl
    one-round rs (q ∷ qs) (suc a) t k u = by (open-question ns t q) refl
      where
      Goal : Client → State n → Set
      Goal c s = Alike (resume (suc a) c) s rs k
      by : (b : Bool) (o : open-question ns t q ≡ b) → Goal (go rs (q ∷ qs) t k nothing u) (spend (q ∷ qs) (state (suc a) t))
      by true  o = subst (Goal (go rs (q ∷ qs) t k nothing u)) (sym (spend-is q qs a t true o)) (subst (λ c → Goal c (spend qs (state a (solved t q)))) (sym (go-is rs q qs t k u true o))
                     (one-round rs qs a (solved t q) k u))
      by false o = subst (Goal (go rs (q ∷ qs) t k nothing u)) (sym (spend-is q qs a t false o)) (subst (λ c → Goal c (spend qs (state (suc a) t))) (sym (go-is rs q qs t k u false o))
                     (one-round rs qs (suc a) t k u))

    after : List Round → Run → Run
    after []       r = r
    after (q ∷ rs) r = after rs (round (λ ns → questions ns q) r)

    -- CA30R's result, and the client's
    Same : Account → Run → Set
    Same w (run-of (state zero    t) k) = (ledger-of (fst w) ≡ t) × (snd w ≡ 0)
    Same w (run-of (state (suc a) t) k) = w ≡ (done t k , suc a)

    private
      nothing-more : (rs : List Round) (t : Ledger n) (k : Limits) → after rs (run-of (state 0 t) k) ≡ run-of (state 0 t) k
      nothing-more []       t k = refl
      nothing-more (_ ∷ rs) t k = nothing-more rs t k

      round-is : (r : Round) (a : Nat) (t : Ledger n) (k : Limits) (b : Bool) → meets k ≡ b →
                 round (λ ns → questions ns r) (run-of (state (suc a) t) k) ≡
                 choose b (run-of (state (suc a) t) k) (run-of (spend (questions ns r t) (state (suc a) t)) (narrower k (limits ns (ledger (spend (questions ns r t) (state (suc a) t))))))
      round-is r a t k b u with highest k ≤ᵇ lowest k
      ... | true  = cong (λ b → choose b (run-of (state (suc a) t) k) (run-of s′ (narrower k (limits ns (ledger s′))))) u
        where
        s′ = spend (questions ns r t) (state (suc a) t)
      ... | false = cong (λ b → choose b (run-of (state (suc a) t) k) (run-of s′ (narrower k (limits ns (ledger s′))))) u
        where
        s′ = spend (questions ns r t) (state (suc a) t)

      over : (rs : List Round) (a : Nat) (t : Ledger n) (k : Limits) → meets k ≡ true → after rs (run-of (state (suc a) t) k) ≡ run-of (state (suc a) t) k
      over []       a t k u = refl
      over (r ∷ rs) a t k u = trans (cong (after rs) (round-is r a t k true u)) (over rs a t k u)

    all-rounds : (rs : List Round) (a : Nat) (t : Ledger n) (k : Limits) → Same (resume a (next rs t k)) (after rs (run-of (state a t) k))
    all-rounds rs zero t k = subst (Same (resume 0 (next rs t k))) (sym (nothing-more rs t k)) (zero-given (next rs t k) t (Keeps.next-keeps (open-question ns) nothing (λ t′ _ → t′ ≡ t) (λ _ _ p → p) rs t k refl))
    all-rounds rs (suc a) t k = by rs (meets k) refl
      where
      by : (rs : List Round) (b : Bool) → meets k ≡ b → Same (resume (suc a) (next rs t k)) (after rs (run-of (state (suc a) t) k))
      by rs       true  u = subst (Same (resume (suc a) (next rs t k))) (sym (over rs a t k u)) (cong (resume (suc a)) (next-is rs t k true u))
      by []       false u = cong (resume (suc a)) (next-is [] t k false u)
      by (r ∷ rs) false u = subst (λ c → Same (resume (suc a) c) (after (r ∷ rs) (run-of (state (suc a) t) k))) (sym (next-is (r ∷ rs) t k false u))
          (subst (λ x → Same w (after rs x)) (sym (round-is r a t k false u)) (go-on (spend (questions ns r t) (state (suc a) t)) (one-round rs (questions ns r t) (suc a) t k u)))
        where
        w = resume (suc a) (go rs (questions ns r t) t k nothing u)
        go-on : (s : State n) → Alike w s rs k → Same w (after rs (run-of s (narrower k (limits ns (ledger s)))))
        go-on (state zero t′)     p = subst (Same w) (sym (nothing-more rs t′ (narrower k (limits ns t′)))) p
        go-on (state (suc e) t′) p = subst (λ w → Same w (after rs (run-of (state (suc e) t′) k′))) (sym p) (all-rounds rs (suc e) t′ k′)
          where
          k′ = narrower k (limits ns t′)

    same-as-run : (allowed : Nat) → Same (resume allowed opened) (run allowed)
    same-as-run allowed = all-rounds rounds allowed (fresh ns) (limits ns (fresh ns))
