{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13I: what a cache must keep if the search goes on after it. For a result of
-- `t` alone the ordered values and the status are enough. For `t >>=ᵀ k` each
-- occurrence needs its value, the decisions that IT made and the fuel that is left.
-- The state that the continuation starts from is then put together at the place of use.
module CA13I.Replay where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA13I.Keys

private variable
  A B : Set

-- One occurrence: the newest of its own decisions comes first.
record Trace (A : Set) : Set where
  constructor trace
  field
    value : A
    made  : Decisions
    spare : Nat
open Trace public

noted : ID → Bool → Trace A → Trace A
noted i b (trace v Δ g) = trace v (Δ ++ ((i , b) ∷ [])) g

each-of : (A → B) → List A → List B
each-of f []       = []
each-of f (x ∷ xs) = f x ∷ each-of f xs

on-answers : (A → B) → Outcome A → Outcome B
on-answers f o = outcome (each-of f (answers o)) (status o)

traced  : Nat → Decisions → Tree A → Outcome (Trace A)
tracedC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome (Trace A)
traced n δ (ret v)        = outcome (trace v [] n ∷ []) exhausted
traced n δ (choice i l r) = tracedC (decided i δ) n δ i l r
traced n δ fail           = outcome [] exhausted
tracedC (just false) n       δ i l r = traced n δ l
tracedC (just true)  n       δ i l r = traced n δ r
tracedC nothing      zero    δ i l r = outcome [] cut
tracedC nothing      (suc n) δ i l r =
  join (on-answers (noted i false) (traced n ((i , false) ∷ δ) l)) (on-answers (noted i true) (traced n ((i , true) ∷ δ) r))

private
  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

  each-++ : (f : A → B) (xs ys : List A) → each-of f (xs ++ ys) ≡ each-of f xs ++ each-of f ys
  each-++ f []       ys = refl
  each-++ f (x ∷ xs) ys = cong (f x ∷_) (each-++ f xs ys)

------------------------------------------------------------------------
-- The traces too depend on the keys only: a trace holds nothing of the state before

same-traces  : (n : Nat) (t : Tree A) {δ ε : Decisions} → Agree (keys t) δ ε → traced n δ t ≡ traced n ε t
same-tracesC : (d : Maybe Bool) (n : Nat) (i : ID) (l r : Tree A) {δ ε : Decisions} → Agree (keys l ++ keys r) δ ε
             → tracedC d n δ i l r ≡ tracedC d n ε i l r
same-traces n (ret _)        a       = refl
same-traces n (choice i l r) {δ} {ε} (e , a) =
  trans (same-tracesC (decided i δ) n i l r a) (cong (λ d → tracedC d n ε i l r) e)
same-traces n fail           a       = refl
same-tracesC (just false) n       i l r a = same-traces n l (agree-left (keys l) (keys r) a)
same-tracesC (just true)  n       i l r a = same-traces n r (agree-right (keys l) (keys r) a)
same-tracesC nothing      zero    i l r a = refl
same-tracesC nothing      (suc n) i l r a = joined
  (cong (on-answers (noted i false)) (same-traces n l (both-extended (keys l) i false (agree-left (keys l) (keys r) a))))
  (cong (on-answers (noted i true)) (same-traces n r (both-extended (keys r) i true (agree-right (keys l) (keys r) a))))

------------------------------------------------------------------------
-- Going on from the traces, at the state of the place of use

goes-on : Decisions → (A → Tree B) → List (Trace A) → Status → Outcome B
goes-on ε k []                 s = outcome [] s
goes-on ε k (trace v Δ g ∷ xs) s = join (search g (Δ ++ ε) (k v)) (goes-on ε k xs s)

replay : Decisions → (A → Tree B) → Outcome (Trace A) → Outcome B
replay ε k o = goes-on ε k (answers o) (status o)

private
  both-assoc : (p q r : Status) → both p (both q r) ≡ both (both p q) r
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  both-comm : (p q : Status) → both p q ≡ both q p
  both-comm exhausted exhausted = refl
  both-comm exhausted cut       = refl
  both-comm cut       exhausted = refl
  both-comm cut       cut       = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  same-outcome : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  same-outcome refl refl = refl

  join-assoc : (o p q : Outcome A) → join o (join p q) ≡ join (join o p) q
  join-assoc o p q = same-outcome (sym (++-assoc (answers o) (answers p) (answers q))) (both-assoc (status o) (status p) (status q))

  -- A status goes past the answers.
  status-in : (ε : Decisions) (k : A → Tree B) (ys : List (Trace A)) (p q : Status)
            → goes-on ε k ys (both p q) ≡ join (outcome [] p) (goes-on ε k ys q)
  status-in ε k []                 p q = refl
  status-in ε k (trace v Δ g ∷ ys) p q = trans (cong (join o) (status-in ε k ys p q)) (same-outcome refl
    (trans (both-assoc (status o) p _) (trans (cong (λ s → both s (status (goes-on ε k ys q))) (both-comm (status o) p)) (sym (both-assoc p (status o) _)))))
    where o = search g (Δ ++ ε) (k v)

  goes-on-++ : (ε : Decisions) (k : A → Tree B) (xs ys : List (Trace A)) (p q : Status)
             → goes-on ε k (xs ++ ys) (both p q) ≡ join (goes-on ε k xs p) (goes-on ε k ys q)
  goes-on-++ ε k []                 ys p q = status-in ε k ys p q
  goes-on-++ ε k (trace v Δ g ∷ xs) ys p q = trans (cong (join (search g (Δ ++ ε) (k v))) (goes-on-++ ε k xs ys p q))
    (join-assoc (search g (Δ ++ ε) (k v)) (goes-on ε k xs p) (goes-on ε k ys q))

  -- The first decision of a trace may as well stand in the state.
  goes-on-noted : (ε : Decisions) (k : A → Tree B) (i : ID) (b : Bool) (xs : List (Trace A)) (s : Status)
                → goes-on ε k (each-of (noted i b) xs) s ≡ goes-on ((i , b) ∷ ε) k xs s
  goes-on-noted ε k i b []                 s = refl
  goes-on-noted ε k i b (trace v Δ g ∷ xs) s = joined (cong (λ δ → search g δ (k v)) (++-assoc Δ ((i , b) ∷ []) ε)) (goes-on-noted ε k i b xs s)

  one-only : (o : Outcome A) → o ≡ join o (outcome [] exhausted)
  one-only o = same-outcome (sym (++-[] (answers o))) (both-comm exhausted (status o))
    where
    ++-[] : (xs : List _) → xs ++ [] ≡ xs
    ++-[] []       = refl
    ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

replayed  : (n : Nat) (t : Tree A) (k : A → Tree B) (δ : Decisions) → search n δ (t >>=ᵀ k) ≡ replay δ k (traced n δ t)
replayedC : (d : Maybe Bool) (n : Nat) (i : ID) (l r : Tree A) (k : A → Tree B) (δ : Decisions)
          → searchC d n δ i (l >>=ᵀ k) (r >>=ᵀ k) ≡ replay δ k (tracedC d n δ i l r)
replayed n (ret v)        k δ = one-only (search n δ (k v))
replayed n (choice i l r) k δ = replayedC (decided i δ) n i l r k δ
replayed n fail           k δ = refl
replayedC (just false) n       i l r k δ = replayed n l k δ
replayedC (just true)  n       i l r k δ = replayed n r k δ
replayedC nothing      zero    i l r k δ = refl
replayedC nothing      (suc n) i l r k δ = trans (joined (replayed n l k _) (replayed n r k _)) (sym
  (trans (goes-on-++ δ k (each-of (noted i false) (answers L)) (each-of (noted i true) (answers R)) (status L) (status R))
         (joined (goes-on-noted δ k i false (answers L) (status L)) (goes-on-noted δ k i true (answers R) (status R)))))
  where
  L = traced n ((i , false) ∷ δ) l
  R = traced n ((i , true) ∷ δ) r

-- The contract: traces made at δ serve at ε, if the two agree on the keys of `t`
-- alone. The continuation may read any key at all.
replay-elsewhere : (n : Nat) (t : Tree A) (k : A → Tree B) {δ ε : Decisions} → Agree (keys t) δ ε
                 → search n ε (t >>=ᵀ k) ≡ replay ε k (traced n δ t)
replay-elsewhere n t k {δ} {ε} a = trans (replayed n t k ε) (cong (replay ε k) (sym (same-traces n t a)))
