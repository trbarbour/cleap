{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q, the theorems: the outcome is the ordinary search's, for every offer, solver
-- budget, fuel, number of probes, number of keys decided at once, guide and earlier
-- decisions. So all these numbers give the same reply. Without a probe the client is the
-- landed one that settles its report immediately (CA23Q).
module CA31Q.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA18B.Justified using (erased)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown; why)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's)
import CA22L.Right as LR
open import CA22L.Judge using (has-fuel)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Search using (Made; made)
open import CA22O.Use using (sum-keys; made-on)
open import CA23Q.Right using (one-whole)
open import CA23Q.Use using (told-late; settled-late; whole-one; if-covered; settle-if)
open import CA24P.Package using (both-indexes)
open import CA26O.Right using (module AnyList)
open import CA27B.Right using (guard-at)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (Fits; fits-after)
open import CA31B.Right using (or-settled; in-parts; or-settled-right)
open import CA30C.Use using (all-tell)
open import CA31C.Hunt using (Reply; a-path; none; stopped)
open import CA31C.Look using (look)
open import CA31C.Right using (hunted-list; hunted-right)
open import CA31C.Use using (all-found; hunted)
open import CA31Q.Join

private
  -- What CA31B does with a path, and CA31C with a hunt
  same-telling : {X : Set} (a : Reply X) (q : List (Nat × Nat) × Verdict) → all-tell (found? a) q ≡ all-found a q
  same-telling (a-path _ _) (xs , it-is s)   = refl
  same-telling (none _ _)   (xs , it-is s)   = refl
  same-telling stopped      (xs , it-is s)   = refl
  same-telling (a-path _ _) (xs , unknown w) = refl
  same-telling (none _ _)   (xs , unknown w) = refl
  same-telling stopped      (xs , unknown w) = refl

  nothing-told : (q : List (Nat × Nat) × Verdict) {X : Set} (o : Outcome (Nat × Nat)) → or-settled (all-found {X = X} stopped q) o ≡ or-settled q o
  nothing-told (xs , it-is s)   o = refl
  nothing-told (xs , unknown w) o = refl

module _ (k m n r : Nat) (g : Assignment) where

  -- The client in terms of the two landed ones
  as-parts : (t : Nat) (P : Point) (T : Tree (Nat × Nat)) → let ks = sum-keys true P in
    joined k m n r g (hints-for t P) T ≡ or-settled (hunted k m n r g (hints-for t P) T) (settled-late m (just ks) (made-on k m true ks t P))
  as-parts t P T = trans (in-parts m (just ks) (found? a) M) (cong (λ q → or-settled q (settled-late m (just ks) M)) (same-telling a (told-late m (just ks) M)))
    where
    ks = sum-keys true P
    M = made-on k m true ks t P
    a = look r g t P ks (same-sum-keys true P) [] n

  joined-right : (w : Route) (T : Tree (Nat × Nat)) → Fits w T → joined k m n r g w T ≡ search m [] T
  joined-right plain           T _    = refl
  joined-right (hints-for t P) _ refl = trans (as-parts t P T)
    (or-settled-right (hunted k m n r g w T) _ (search m [] T) (hunted-list k m n r g w T refl) (hunted-right k m n r g w T refl) again)
    where
    w = hints-for t P
    T = guard-at t P
    ks = sum-keys true P
    module A = AnyList k m t P (support P)
    again : settled-late m (just ks) (made-on k m true ks t P) ≡ search m [] T
    again = trans (one-whole k m both-indexes the-sum's w T) (trans (LR.same-whole k m the-sum's w T)
      (trans (A.outcome-is the-sum's) (cong (search m []) (erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) (support P)))))

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    -- Answers, order, repetitions and status
    ask-joined-right : ask-joined k m n r g o s γ δ ≡ search m δ (tree o s γ)
    ask-joined-right = trans (joined-right (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))

-- The same reply for any two hunts and solver budgets
same-reply : (k k′ m n n′ r r′ : Nat) (g g′ : Assignment) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions)
           → ask-joined k m n r g o s γ δ ≡ ask-joined k′ m n′ r′ g′ o s γ δ
same-reply k k′ m n n′ r r′ g g′ o s γ δ = trans (ask-joined-right k m n r g o s γ δ) (sym (ask-joined-right k′ m n′ r′ g′ o s γ δ))

-- Without a probe: immediate settlement, for any route, tree and guide
no-probe : (k m r : Nat) (g : Assignment) (w : Route) (T : Tree (Nat × Nat)) → joined k m 0 r g w T ≡ whole-one k m both-indexes the-sum's w T
no-probe k m r g plain           T = refl
no-probe k m r g (hints-for t P) T = trans (as-parts k m 0 r g t P T)
  (trans (nothing-told (told-late m (just ks) M) (settled-late m (just ks) M)) (at-once M))
  where
  ks = sum-keys true P
  M = made-on k m true ks t P
  at-once : (M : Made _ (Nat × Nat)) → or-settled (told-late m (just ks) M) (settled-late m (just ks) M) ≡ settled-late m (just ks) M
  at-once (made xs cut       us)       = refl
  at-once (made xs exhausted [])       = refl
  at-once (made xs exhausted (u ∷ us)) = by (has-fuel (just ks) m)
    where
    by : (b : Bool) → or-settled (xs , if-covered b (why (just ks))) (outcome xs (settle-if b (u ∷ us))) ≡ outcome xs (settle-if b (u ∷ us))
    by true  = refl
    by false = refl
