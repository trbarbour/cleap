{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R, theorems about the parts, for any ledger, questions and limits. It doesn't matter
-- how the solves are divided. More solves only make the best limits narrower, also if the limits
-- of a new plan are worse. What is paid is what was solved. If anything is left, the client is
-- done, and a client that is done without knowing the number has no question left that is worth a
-- solve. And the client learns nothing but the answers.

module CA31R.Splits where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (smaller ; smaller-fits ; _≤ᵇ_ ; choose ; Means ; tested ; +-assoc ; +-zero)
open import CA15C.Finite using (size)
open import CA30R.Ledger using (Limits ; from-to ; larger)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum ; _⊒_ ; ⊒-refl ; ⊒-trans)
open import CA31R.Client

narrower-is : (k k′ : Limits) → k ⊒ narrower k k′
narrower-is (from-to l h) (from-to l′ h′) = by (l ≤ᵇ l′) (tested l l′) , fst (smaller-fits h h′ (smaller h h′) (≤-refl (smaller h h′)))
  where
  by : (b : Bool) → Means l l′ b → l ≤ choose b l′ l
  by true  p = p
  by false _ = ≤-refl l

private
  none-left : {A : Set} {a : Nat} → zero ≡ suc a → A
  none-left ()

  differ : {A : Set} → false ≡ true → A
  differ ()

module _ {L Q R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) where
  open Clients R ask
  open Between bounds questions last period

  ----------------------------------------------------------------------
  -- 1. What a checkpoint and a solve keep, every client keeps.

  module Keeps (P : L → Limits → Set) (checked : (t : L) (k : Limits) → P t k → P t (narrower k (bounds t))) where

    Holds : Client → Set
    Holds c = P (ledger-of c) (best c)

    finish-keeps : (t : L) (k : Limits) (u : meets k ≡ false) (s : Next t) → P t k → Holds (finish t k u s)
    finish-keeps t k u none          p = p
    finish-keeps t k u (found _ _ _) p = p

    mutual

      next-keeps : (rs : List R) (t : L) (k : Limits) → P t k → Holds (next rs t k)
      next-keeps rs t k = next-if-keeps rs t k (meets k) refl

      next-if-keeps : (rs : List R) (t : L) (k : Limits) (b : Bool) (u : meets k ≡ b) → P t k → Holds (next-if rs t k b u)
      next-if-keeps rs       t k true  _ p = p
      next-if-keeps []       t k false u p = finish-keeps t k u (search t (last t)) p
      next-if-keeps (r ∷ rs) t k false u p = go-keeps rs t k period u (search t (questions r t)) p

      go-keeps : (rs : List R) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) (s : Next t) → P t k → Holds (go rs t k d u s)
      go-keeps rs t k d u none          p = next-keeps rs t (narrower k (bounds t)) (checked t k p)
      go-keeps rs t k d u (found _ _ _) p = p

    check-keeps : (rs : List R) (qs : List Q) (t : L) (k : Limits) (b : Bool) (u : meets k ≡ b) → P t k → Holds (check-if rs qs t k b u)
    check-keeps rs qs t k true  _ p = p
    check-keeps rs qs t k false u p = go-keeps rs t k period u (search t qs) p

    onward-keeps : (rs : List R) (qs : List Q) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → P t k → Holds (onward rs qs t k d u)
    onward-keeps rs qs t k nothing        u p = go-keeps rs t k nothing u (search t qs) p
    onward-keeps rs qs t k (just (suc d)) u p = go-keeps rs t k (just d) u (search t qs) p
    onward-keeps rs qs t k (just zero)    u p = check-keeps rs qs t (narrower k (bounds t)) (meets (narrower k (bounds t))) refl (checked t k p)

    module _ (solve : L → Q → L) (answered : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → P t k → P (solve t q) k) where
      open Given solve

      resume-keeps : (a : Nat) (c : Client) → Holds c → Holds (fst (resume a c))
      resume-keeps a       (done _ _)                  p = p
      resume-keeps zero    (waiting _ _ _ _ _ _ _ _)   p = p
      resume-keeps (suc a) (waiting t k d q qs rs u o) p = resume-keeps a (onward rs qs (solve t q) k d u) (onward-keeps rs qs (solve t q) k d u (answered t k q o p))

  ----------------------------------------------------------------------
  -- 2. A client that is done either knows the number, or its last source has no question that is
  -- worth a solve.

  NoneAsked : L → List Q → Set
  NoneAsked t []       = ⊤
  NoneAsked t (q ∷ qs) = (ask t q ≡ false) × NoneAsked t qs

  Complete : Client → Set
  Complete (done t k)                = (meets k ≡ true) ⊎ NoneAsked t (last t)
  Complete (waiting _ _ _ _ _ _ _ _) = ⊤

  private
    mutual

      none-asked : (t : L) (qs : List Q) → search t qs ≡ none → NoneAsked t qs
      none-asked t []       e = tt
      none-asked t (q ∷ qs) e = none-asked-if t q qs (ask t q) refl e

      none-asked-if : (t : L) (q : Q) (qs : List Q) (b : Bool) (o : ask t q ≡ b) → search-if t q qs b o ≡ none → NoneAsked t (q ∷ qs)
      none-asked-if t q qs true  o ()
      none-asked-if t q qs false o e = o , none-asked t qs e

    finish-complete : (t : L) (k : Limits) (u : meets k ≡ false) (s : Next t) → search t (last t) ≡ s → Complete (finish t k u s)
    finish-complete t k u none          e = inr (none-asked t (last t) e)
    finish-complete t k u (found _ _ _) e = tt

    mutual

      next-complete : (rs : List R) (t : L) (k : Limits) (b : Bool) (u : meets k ≡ b) → Complete (next-if rs t k b u)
      next-complete rs       t k true  u = inl u
      next-complete []       t k false u = finish-complete t k u (search t (last t)) refl
      next-complete (r ∷ rs) t k false u = go-complete rs t k period u (search t (questions r t))

      go-complete : (rs : List R) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) (s : Next t) → Complete (go rs t k d u s)
      go-complete rs t k d u none          = next-complete rs t (narrower k (bounds t)) (meets (narrower k (bounds t))) refl
      go-complete rs t k d u (found _ _ _) = tt

    check-complete : (rs : List R) (qs : List Q) (t : L) (k : Limits) (b : Bool) (u : meets k ≡ b) → Complete (check-if rs qs t k b u)
    check-complete rs qs t k true  u = inl u
    check-complete rs qs t k false u = go-complete rs t k period u (search t qs)

    onward-complete : (rs : List R) (qs : List Q) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → Complete (onward rs qs t k d u)
    onward-complete rs qs t k nothing        u = go-complete rs t k nothing u (search t qs)
    onward-complete rs qs t k (just (suc d)) u = go-complete rs t k (just d) u (search t qs)
    onward-complete rs qs t k (just zero)    u = check-complete rs qs t (narrower k (bounds t)) (meets (narrower k (bounds t))) refl

  opened-complete : (rs : List R) (t : L) → Complete (opened rs t)
  opened-complete rs t = next-complete rs t (bounds t) (meets (bounds t)) refl

  module _ (solve : L → Q → L) where
    open Given solve

    resume-complete : (a : Nat) (c : Client) → Complete c → Complete (fst (resume a c))
    resume-complete a       (done _ _)                  p = p
    resume-complete zero    (waiting _ _ _ _ _ _ _ _)   p = p
    resume-complete (suc a) (waiting t k d q qs rs u _) p = resume-complete a (onward rs qs (solve t q) k d u) (onward-complete rs qs (solve t q) k d u)

    --------------------------------------------------------------------
    -- 3. The division into parts doesn't matter: the whole client is the same, and what is left.

    two-parts : (a b : Nat) (c : Client) → resume (a + b) c ≡ add b (resume a c)
    two-parts a       b (done _ _)                  = refl
    two-parts zero    b (waiting _ _ _ _ _ _ _ _)   = refl
    two-parts (suc a) b (waiting t k d q qs rs u _) = two-parts a b (onward rs qs (solve t q) k d u)

    parts-don't-matter : (as : List Nat) (c : Client) → add-all as (c , 0) ≡ resume (sum as) c
    parts-don't-matter as c = trans (cong (add-all as) (sym (nothing-given c))) (from 0 as)
      where
      nothing-given : (c : Client) → resume 0 c ≡ (c , 0)
      nothing-given (done _ _)                = refl
      nothing-given (waiting _ _ _ _ _ _ _ _) = refl

      from : (a : Nat) (as : List Nat) → add-all as (resume a c) ≡ resume (a + sum as) c
      from a []       = cong (λ b → resume b c) (sym (+-zero a))
      from a (b ∷ as) = trans (cong (add-all as) (sym (two-parts a b c))) (trans (from (a + b) as) (cong (λ e → resume e c) (+-assoc a b (sum as))))

    same-total : (as bs : List Nat) (c : Client) → sum as ≡ sum bs → add-all as (c , 0) ≡ add-all bs (c , 0)
    same-total as bs c e = trans (parts-don't-matter as c) (trans (cong (λ a → resume a c) e) (sym (parts-don't-matter bs c)))

    --------------------------------------------------------------------
    -- 4. More solves only narrow the best limits.

    nested : (a : Nat) (c : Client) → best c ⊒ best (fst (resume a c))
    nested a c = Keeps.resume-keeps (λ _ k → best c ⊒ k) (λ t k p → ⊒-trans (best c) k (narrower k (bounds t)) p (narrower-is k (bounds t))) solve (λ _ _ _ _ p → p) a c (⊒-refl (best c))

    --------------------------------------------------------------------
    -- 5. What is paid, and that the ledger has these answers and no others

    bill : Nat → Client → List Q
    bill a       (done _ _)                  = []
    bill zero    (waiting _ _ _ _ _ _ _ _)   = []
    bill (suc a) (waiting t k d q qs rs u _) = q ∷ bill a (onward rs qs (solve t q) k d u)

    paid-and-left : (a : Nat) (c : Client) → size (bill a c) + snd (resume a c) ≡ a
    paid-and-left a       (done _ _)                  = refl
    paid-and-left zero    (waiting _ _ _ _ _ _ _ _)   = refl
    paid-and-left (suc a) (waiting t k d q qs rs u _) = cong suc (paid-and-left a (onward rs qs (solve t q) k d u))

    answers : List Q → L → L
    answers []       t = t
    answers (q ∷ qs) t = answers qs (solve t q)

    onward-ledger : (rs : List R) (qs : List Q) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → ledger-of (onward rs qs t k d u) ≡ t
    onward-ledger rs qs t k d u = Keeps.onward-keeps (λ t′ _ → t′ ≡ t) (λ _ _ p → p) rs qs t k d u refl

    ledger-is : (a : Nat) (c : Client) → ledger-of (fst (resume a c)) ≡ answers (bill a c) (ledger-of c)
    ledger-is a       (done _ _)                  = refl
    ledger-is zero    (waiting _ _ _ _ _ _ _ _)   = refl
    ledger-is (suc a) (waiting t k d q qs rs u _) = trans (ledger-is a c) (cong (answers (bill a c)) (onward-ledger rs qs (solve t q) k d u))
      where
      c = onward rs qs (solve t q) k d u

    --------------------------------------------------------------------
    -- 6. A client that is done takes nothing more. That is so if the best limits meet, and also if
    -- anything is left.

    Done : Client → Set
    Done c = (a : Nat) → resume a c ≡ (c , a)

    done-if-known : (c : Client) → meets (best c) ≡ true → Done c
    done-if-known (done _ _)                m a = refl
    done-if-known (waiting _ _ _ _ _ _ u _) m a = differ (trans (sym u) m)

    done-if-left : (a l : Nat) (c : Client) → snd (resume a c) ≡ suc l → Done (fst (resume a c))
    done-if-left a       l (done _ _)                  e b = refl
    done-if-left zero    l (waiting _ _ _ _ _ _ _ _)   e   = none-left e
    done-if-left (suc a) l (waiting t k d q qs rs u _) e   = done-if-left a l (onward rs qs (solve t q) k d u) e

  ----------------------------------------------------------------------
  -- 7. Two ways to answer that agree on every question give the same client. So a client can't
  -- tell apart what the answers don't tell apart, however much it is given.

  same-answers : (solve solve′ : L → Q → L) → ((t : L) (q : Q) → solve t q ≡ solve′ t q) →
                 (a : Nat) (c : Client) → Given.resume solve a c ≡ Given.resume solve′ a c
  same-answers solve solve′ h a       (done _ _)                  = refl
  same-answers solve solve′ h zero    (waiting _ _ _ _ _ _ _ _)   = refl
  same-answers solve solve′ h (suc a) (waiting t k d q qs rs u _) =
    trans (same-answers solve solve′ h a (onward rs qs (solve t q) k d u)) (cong (λ t → Given.resume solve′ a (onward rs qs t k d u)) (h t q))
