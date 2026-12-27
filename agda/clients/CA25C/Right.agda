{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C: every handle for a query answers as CA23Q does when it is asked anew, in every
-- order of requests: the same answers, the same verdict with its reason, and the same settled
-- outcome. So these are right for the ordinary search.
module CA25C.Right where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Priced; why; Verdict)
open import CA20F.Right using (Right)
open import CA20F.Use using (Evidence)
open import CA22L.Judge using (has-fuel)
open import CA22O.Search
open import CA22O.Use
open import CA23Q.Use
import CA23Q.Right as Q
open import CA25C.Session

private
  quick-made : {n : Nat} (k m : Nat) (js : Priced) (R : Made n (Nat × Nat)) → quick-of (keep-made k m js R) ≡ told-late m js R
  quick-made k m js (made xs w us) = cong (xs ,_) (by w us (has-fuel js m))
    where
    by : {n : Nat} (w : Status) (us : List (Skip n (Nat × Nat))) (b : Bool) → verdict-of (decide w us b (why js)) ≡ says-late w us b (why js)
    by cut       us      b     = refl
    by exhausted []      b     = refl
    by exhausted (_ ∷ _) true  = refl
    by exhausted (_ ∷ _) false = refl

  final-made : {n : Nat} (k m : Nat) (js : Priced) (R : Made n (Nat × Nat)) → final-of (keep-made k m js R) ≡ settled-late m js R
  final-made k m js (made xs w us) = cong (outcome xs) (by w us (has-fuel js m))
    where
    by : {n : Nat} (w : Status) (us : List (Skip n (Nat × Nat))) (b : Bool) → status-of (decide w us b (why js)) ≡ both w (settle-late us b)
    by cut       us      b     = refl
    by exhausted []      b     = refl
    by exhausted (_ ∷ _) true  = refl
    by exhausted (_ ∷ _) false = refl

  quick-plain : (k m : Nat) (o : Outcome (Nat × Nat)) → quick-of (keep-outcome k m o) ≡ from-outcome o
  quick-plain k m (outcome xs s) = refl

  final-plain : (k m : Nat) (o : Outcome (Nat × Nat)) → final-of (keep-outcome k m o) ≡ o
  final-plain k m (outcome xs s) = refl

module _ (k m : Nat) (x : Indexes) (v : Evidence) where

  quick-kept : (r : Route) (T : Tree (Nat × Nat)) → quick-of (keep k m x v r T) ≡ quick-one k m x v r T
  quick-kept (hints-for t P) T = quick-made k m (counted (gathering x) v P (sum-keys (gathering x) P)) (made-on k m (solver x) (sum-keys (gathering x) P) t P)
  quick-kept plain           T = quick-plain k m (search m [] T)

  final-kept : (r : Route) (T : Tree (Nat × Nat)) → final-of (keep k m x v r T) ≡ whole-one k m x v r T
  final-kept (hints-for t P) T = final-made k m (counted (gathering x) v P (sum-keys (gathering x) P)) (made-on k m (solver x) (sum-keys (gathering x) P) t P)
  final-kept plain           T = final-plain k m (search m [] T)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (h : Handle k m x v o s γ) where

  same-quick : quick-now h ≡ ask-quick-one k m x v o s γ
  same-quick = trans (cong quick-of (genuine h)) (quick-kept k m x v (route o s γ) (tree o s γ))

  same-final : final h ≡ ask-one k m x v o s γ
  same-final = trans (cong final-of (genuine h)) (final-kept k m x v (route o s γ) (tree o s γ))

  same-replies : (ds : List Demand) → serve h ds ≡ each-alone k m x v o s γ ds
  same-replies []       = refl
  same-replies (d ∷ ds) = both-same (trans (cong (λ q → reply d q (final h)) same-quick) (cong (reply d (ask-quick-one k m x v o s γ)) same-final)) (same-replies ds)
    where
    both-same : {a b : Reply} {as bs : List Reply} → a ≡ b → as ≡ bs → (a ∷ as) ≡ (b ∷ bs)
    both-same refl refl = refl

  -- For the ordinary search
  private reference = search m [] (tree o s γ)

  answers-kept : fst (quick-now h) ≡ answers reference
  answers-kept = trans (cong fst same-quick) (Q.answers-one k m x v o s γ)

  verdict-kept : Right (snd (quick-now h)) reference
  verdict-kept = by same-quick (Q.verdict-one k m x v o s γ)
    where
    by : {p q : List (Nat × Nat) × Verdict} → p ≡ q → Right (snd q) reference → Right (snd p) reference
    by refl r = r

  outcome-kept : final h ≡ reference
  outcome-kept = trans same-final (Q.outcome-one k m x v o s γ)

-- Two handles for the same inputs can't be told apart by their replies.
any-handle : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} {k m : Nat} {x : Indexes} {v : Evidence} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ}
           (h j : Handle k m x v o s γ) → results h ≡ results j
any-handle h (handle _ refl) = genuine h
