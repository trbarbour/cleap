{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, the theorems for every client and every certificate.
--
-- * It doesn't matter how the credit is divided.
-- * As long as the client alone would use all its solves, it is just the client alone. Without a budget for probes that is always so.
-- * The limits are never wider than those of the client alone with the same solves.
-- * With CA34K's law nothing is paid twice, by the client or as a probe.
-- * Each solve is paid or left, and each probe comes from the budget.
-- * If any solves are left, the limits meet, or the budget is used up, or the certificate has no question.

module CA35S.Spent where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA15C.Finite using (size)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum ; _⊒_ ; ⊒-refl ; ⊒-trans)
open import CA31R.Client
open import CA31R.Splits
open import CA34K.Once using (Each ; Different ; each-map ; Law)
open import CA35K.Paid using (ledger-given)
open import CA35S.Probes

private
  differ : {A : Set} → true ≡ false → A
  differ ()

  none-left : {A : Set} {a : Nat} → zero ≡ suc a → A
  none-left ()

  suc-out : (a b : Nat) → a + suc b ≡ suc (a + b)
  suc-out zero    b = refl
  suc-out (suc a) b = cong suc (suc-out a b)

module _ {L Q R P : Set} {V : L → Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L)
         (look-for : (t : L) → P → Look ask P V t) where
  open Probing ask bounds questions last period solve pay look-for

  ----------------------------------------------------------------------
  -- 1. The division into parts

  mutual

    in-two : (a b : Nat) (s : State) → spend (a + b) s ≡ spend-more b (spend a s)
    in-two zero    b s                                                = refl
    in-two (suc a) b (state (waiting t k d q qs rs u _) p m n ps) = in-two a b (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps))
    in-two (suc a) b (state (done t k) p m n ps)                   = probes-in-two a b t k p m n ps (meets k) refl

    probes-in-two : (a b : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → meets k ≡ e → probes (a + b) t k p m n ps e ≡ spend-more b (probes a t k p m n ps e)
    probes-in-two a b t k p m       n ps true  e = sym (cong (probes (a + b) t k p m n ps) e)
    probes-in-two a b t k p zero    n ps false e = sym (cong (probes (a + b) t k p zero n ps) e)
    probes-in-two a b t k p (suc m) n ps false e = by (look-for t p) refl
      where
      by : (w : Look ask P V t) → look-for t p ≡ w → probed-with (a + b) t k p m n ps w ≡ spend-more b (probed-with a t k p m n ps w)
      by (told _)       f = sym (trans (cong (probes (a + b) t k p (suc m) n ps) e) (cong (probed-with (a + b) t k p m n ps) f))
      by (probe q _ p′) _ = in-two a b (state (with-ledger (pay t q) (done t k)) p′ m (suc n) (q ∷ ps))

  parts-don't-matter′ : (as : List Nat) (s : State) → spend-all as (s , 0) ≡ spend (sum as) s
  parts-don't-matter′ = from 0
    where
    from : (a : Nat) (as : List Nat) (s : State) → spend-all as (spend a s) ≡ spend (a + sum as) s
    from a []       s = cong (λ b → spend b s) (sym (+-zero a))
    from a (b ∷ as) s = trans (cong (spend-all as) (sym (in-two a b s))) (trans (from (a + b) as s) (cong (λ e → spend e s) (+-assoc a b (sum as))))

  ----------------------------------------------------------------------
  -- 2. Beside the client alone

  alone : Nat → Client → Account
  alone = resume

  -- Nothing left for the client alone: then no probe was paid, and all is as without the certificate.
  same-while-busy : (a : Nat) (c : Client) (p : P) (m n : Nat) (ps : List Q) → snd (alone a c) ≡ 0 →
                    let s , left = spend a (state c p m n ps) in (client s ≡ fst (alone a c)) × ((left ≡ 0) × ((budget s ≡ m) × (probed s ≡ n)))
  same-while-busy zero    (done _ _)                  p m n ps e = refl , refl , refl , refl
  same-while-busy zero    (waiting _ _ _ _ _ _ _ _)   p m n ps e = refl , refl , refl , refl
  same-while-busy (suc a) (waiting t k d q qs rs u _) p m n ps e = same-while-busy a (onward rs qs (solve t q) k d u) p m n (q ∷ ps) e
  same-while-busy (suc a) (done _ _)                  p m n ps e = none-left (sym e)

  -- Without a budget it is the client alone, whatever the credit is.
  without-budget : (a : Nat) (c : Client) (p : P) (n : Nat) (ps : List Q) → let s , left = spend a (state c p 0 n ps) in ((client s , left) ≡ alone a c) × (probed s ≡ n)
  without-budget zero    (done _ _)                  p n ps = refl , refl
  without-budget zero    (waiting _ _ _ _ _ _ _ _)   p n ps = refl , refl
  without-budget (suc a) (waiting t k d q qs rs u _) p n ps = without-budget a (onward rs qs (solve t q) k d u) p n (q ∷ ps)
  without-budget (suc a) (done t k)                  p n ps = by (meets k)
    where
    by : (e : Bool) → let s , left = probes a t k p 0 n ps e in ((client s , left) ≡ (done t k , suc a)) × (probed s ≡ n)
    by true  = refl , refl
    by false = refl , refl

  ----------------------------------------------------------------------
  -- 3. What a checkpoint, a solve and a probe keep

  module Kept (Good : L → Limits → Set) (checked : (t : L) (k : Limits) → Good t k → Good t (narrower k (bounds t)))
              (answered : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → Good t k → Good (solve t q) k)
              (paid-for : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → Good t k → Good (pay t q) k) where
    private
      module K = Keeps ask bounds questions last period Good checked

    Holds : State → Set
    Holds s = Good (ledger-of (client s)) (best (client s))

    mutual

      spend-keeps : (a : Nat) (s : State) → Holds s → Holds (fst (spend a s))
      spend-keeps zero    s                                                h = h
      spend-keeps (suc a) (state (waiting t k d q qs rs u o) p m n ps) h = spend-keeps a (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps)) (K.onward-keeps rs qs (solve t q) k d u (answered t k q o h))
      spend-keeps (suc a) (state (done t k) p m n ps)                   h = probes-keep a t k p m n ps (meets k) h

      probes-keep : (a : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → Good t k → Holds (fst (probes a t k p m n ps e))
      probes-keep a t k p m       n ps true  h = h
      probes-keep a t k p zero    n ps false h = h
      probes-keep a t k p (suc m) n ps false h = by (look-for t p)
        where
        by : (w : Look ask P V t) → Holds (fst (probed-with a t k p m n ps w))
        by (told _)       = h
        by (probe q o p′) = spend-keeps a _ (K.next-keeps [] (pay t q) (narrower k (bounds (pay t q))) (checked (pay t q) k (paid-for t k q o h)))

  only-narrower : (a : Nat) (s : State) → best (client s) ⊒ best (client (fst (spend a s)))
  only-narrower a s = Kept.spend-keeps (λ _ k → best (client s) ⊒ k) (λ t k p → ⊒-trans (best (client s)) k (narrower k (bounds t)) p (narrower-is k (bounds t))) (λ _ _ _ _ p → p) (λ _ _ _ _ p → p) a s (⊒-refl (best (client s)))

  -- With the same solves the limits are at least as good as those of the client alone.
  never-wider : (a : Nat) (c : Client) (p : P) (m n : Nat) (ps : List Q) → best (fst (alone a c)) ⊒ best (client (fst (spend a (state c p m n ps))))
  never-wider zero    c@(done _ k)                  p m n ps = ⊒-refl k
  never-wider zero    c@(waiting _ k _ _ _ _ _ _)   p m n ps = ⊒-refl k
  never-wider (suc a) (waiting t k d q qs rs u _) p m n ps = never-wider a (onward rs qs (solve t q) k d u) p m n (q ∷ ps)
  never-wider (suc a) (done t k)                  p m n ps = only-narrower (suc a) (state (done t k) p m n ps)

  ----------------------------------------------------------------------
  -- 4. Nothing is paid twice.

  module _ {Same : Q → Q → Set} (law : Law ask solve Same) (leaves : (t : L) (q : Q) → Law.Settled law (pay t q) q)
           (keeps : (t : L) (q p : Q) → Law.Settled law t p → Law.Settled law (pay t q) p) where
    open Law law

    -- Of two that are alike: the later one comes first in the list.
    record Good (s : State) : Set where
      constructor good
      field
        no-two  : Different (λ earlier later → Same later earlier) (paid s)
        settled : Each (Settled (ledger-of (client s))) (paid s)
    open Good public

    private
      Unlike : List Q → Set
      Unlike = Different (λ earlier later → Same later earlier)

      new-one : (t : L) (q : Q) (ps : List Q) → ask t q ≡ true → Each (Settled t) ps → Each (λ p → Same q p → ⊥) ps
      new-one t q ps o = each-map (λ p g s → differ (trans (sym o) (closed t q p g s))) ps

    mutual

      spend-good : (a : Nat) (s : State) → Good s → Good (fst (spend a s))
      spend-good zero    s                                                g          = g
      spend-good (suc a) (state (waiting t k d q qs rs u o) p m n ps) (good e h) = spend-good a (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps))
        (good (new-one t q ps o h , e) (subst (λ t → Each (Settled t) (q ∷ ps)) (sym (onward-ledger ask bounds questions last period solve rs qs (solve t q) k d u)) (settles t q , each-map (λ p → still t q p) ps h)))
      spend-good (suc a) (state (done t k) p m n ps)                   g          = probes-good a t k p m n ps (meets k) g

      probes-good : (a : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → Good (state (done t k) p m n ps) → Good (fst (probes a t k p m n ps e))
      probes-good a t k p m       n ps true  (good e h) = good e h
      probes-good a t k p zero    n ps false (good e h) = good e h
      probes-good a t k p (suc m) n ps false (good e h) = by (look-for t p)
        where
        by : (w : Look ask P V t) → Good (fst (probed-with a t k p m n ps w))
        by (told _)       = good e h
        by (probe q o p′) = spend-good a _ (good (new-one t q ps o h , e)
          (subst (λ t → Each (Settled t) (q ∷ ps)) (sym (ledger-given ask bounds questions last period solve pay (pay t q) (done t k))) (leaves t q , each-map (λ p → keeps t q p) ps h)))

    paid-once : (a : Nat) (c : Client) (p : P) (m : Nat) → Unlike (paid (fst (spend a (begin c p m))))
    paid-once a c p m = no-two (spend-good a (begin c p m) (good tt tt))

    -- What was settled at the start isn't paid at all.
    module _ (r : Q) where
      Not-paid : State → Set
      Not-paid s = Settled (ledger-of (client s)) r × Each (λ q → Same q r → ⊥) (paid s)

      mutual

        spend-not : (a : Nat) (s : State) → Not-paid s → Not-paid (fst (spend a s))
        spend-not zero    s                                                h        = h
        spend-not (suc a) (state (waiting t k d q qs rs u o) p m n ps) (h , hs) = spend-not a (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps))
          (subst (λ t → Settled t r) (sym (onward-ledger ask bounds questions last period solve rs qs (solve t q) k d u)) (still t q r h) , ((λ g → differ (trans (sym o) (closed t q r h g))) , hs))
        spend-not (suc a) (state (done t k) p m n ps)                   h        = probes-not a t k p m n ps (meets k) h

        probes-not : (a : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → Not-paid (state (done t k) p m n ps) → Not-paid (fst (probes a t k p m n ps e))
        probes-not a t k p m       n ps true  h        = h
        probes-not a t k p zero    n ps false h        = h
        probes-not a t k p (suc m) n ps false (h , hs) = by (look-for t p)
          where
          by : (w : Look ask P V t) → Not-paid (fst (probed-with a t k p m n ps w))
          by (told _)       = h , hs
          by (probe q o p′) = spend-not a _ (subst (λ t → Settled t r) (sym (ledger-given ask bounds questions last period solve pay (pay t q) (done t k))) (keeps t q r h) , ((λ g → differ (trans (sym o) (closed t q r h g))) , hs))

      known-not-paid : (a : Nat) (c : Client) (p : P) (m : Nat) → Settled (ledger-of c) r → Each (λ q → Same q r → ⊥) (paid (fst (spend a (begin c p m))))
      known-not-paid a c p m h = snd (spend-not a (begin c p m) (h , tt))

  ----------------------------------------------------------------------
  -- 5. The accounts

  mutual

    all-spent : (a : Nat) (s : State) → let s′ , left = spend a s in size (paid s′) + left ≡ size (paid s) + a
    all-spent zero    s                                                = refl
    all-spent (suc a) (state (waiting t k d q qs rs u _) p m n ps) = trans (all-spent a (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps))) (sym (suc-out (size ps) a))
    all-spent (suc a) (state (done t k) p m n ps)                   = probes-spent a t k p m n ps (meets k)

    probes-spent : (a : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → let s′ , left = probes a t k p m n ps e in size (paid s′) + left ≡ size ps + suc a
    probes-spent a t k p m       n ps true  = refl
    probes-spent a t k p zero    n ps false = refl
    probes-spent a t k p (suc m) n ps false = by (look-for t p)
      where
      by : (w : Look ask P V t) → let s′ , left = probed-with a t k p m n ps w in size (paid s′) + left ≡ size ps + suc a
      by (told _)       = refl
      by (probe q _ p′) = trans (all-spent a (state (with-ledger (pay t q) (done t k)) p′ m (suc n) (q ∷ ps))) (sym (suc-out (size ps) a))

  mutual

    from-budget : (a : Nat) (s : State) → let s′ = fst (spend a s) in probed s′ + budget s′ ≡ probed s + budget s
    from-budget zero    s                                                = refl
    from-budget (suc a) (state (waiting t k d q qs rs u _) p m n ps) = from-budget a (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps))
    from-budget (suc a) (state (done t k) p m n ps)                   = probes-from a t k p m n ps (meets k)

    probes-from : (a : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → let s′ = fst (probes a t k p m n ps e) in probed s′ + budget s′ ≡ n + m
    probes-from a t k p m       n ps true  = refl
    probes-from a t k p zero    n ps false = refl
    probes-from a t k p (suc m) n ps false = by (look-for t p)
      where
      by : (w : Look ask P V t) → let s′ = fst (probed-with a t k p m n ps w) in probed s′ + budget s′ ≡ n + suc m
      by (told _)       = refl
      by (probe q _ p′) = trans (from-budget a (state (with-ledger (pay t q) (done t k)) p′ m (suc n) (q ∷ ps))) (sym (suc-out n m))

  ----------------------------------------------------------------------
  -- 6. When solves are left

  Ended : State → Set
  Ended s = (meets (best (client s)) ≡ true) ⊎ ((budget s ≡ 0) ⊎ Σ (V (ledger-of (client s))) λ v → look-for (ledger-of (client s)) (place s) ≡ told v)

  mutual

    ended : (a l : Nat) (s : State) → snd (spend a s) ≡ suc l → Ended (fst (spend a s))
    ended zero    l s                                                e = none-left e
    ended (suc a) l (state (waiting t k d q qs rs u _) p m n ps) e = ended a l (state (onward rs qs (solve t q) k d u) p m n (q ∷ ps)) e
    ended (suc a) l (state (done t k) p m n ps)                   e = probes-ended a l t k p m n ps (meets k) refl e

    probes-ended : (a l : Nat) (t : L) (k : Limits) (p : P) (m n : Nat) (ps : List Q) (e : Bool) → meets k ≡ e → snd (probes a t k p m n ps e) ≡ suc l → Ended (fst (probes a t k p m n ps e))
    probes-ended a l t k p m       n ps true  f e = inl f
    probes-ended a l t k p zero    n ps false f e = inr (inl refl)
    probes-ended a l t k p (suc m) n ps false f   = by (look-for t p) refl
      where
      by : (w : Look ask P V t) → look-for t p ≡ w → snd (probed-with a t k p m n ps w) ≡ suc l → Ended (fst (probed-with a t k p m n ps w))
      by (told v)       g e = inr (inr (v , g))
      by (probe q _ p′) g e = ended a l (state (with-ledger (pay t q) (done t k)) p′ m (suc n) (q ∷ ps)) e
