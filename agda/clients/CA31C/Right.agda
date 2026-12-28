{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C, the theorems about the client, for every offer, solver budget, fuel, number of
-- probes, number of keys decided at once, guide and earlier decisions. What it tells is
-- right, and once settled its outcome is the ordinary search's. Without a probe it is the
-- pruned search that is settled immediately.
module CA31C.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; Right)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Use using (sum-keys)
open import CA27B.Right using (guard-at)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (found-verdict; list-at; verdict-at; Fits; fits-after)
open import CA28O.Use using (one-search)
open import CA29S.Right using (cut-at)
open import CA30Q.Desk using (settle)
open import CA30Q.Exact using (settle-right)
open import CA31C.Look
open import CA31C.Hunt using (Reply; a-path; none; stopped)
open import CA31C.Use

module _ (k m n r : Nat) (g : Assignment) where

  hunted-list : (w : Route) (T : Tree (Nat × Nat)) → Fits w T → fst (hunted k m n r g w T) ≡ answers (search m [] T)
  hunted-list plain           T _    = refl
  hunted-list (hints-for t P) _ refl = trans (cong fst (found-verdict k m t P)) (list-at k m t P)

  hunted-right : (w : Route) (T : Tree (Nat × Nat)) → Fits w T → Right (snd (hunted k m n r g w T)) (search m [] T)
  hunted-right plain           T _    = refl
  hunted-right (hints-for t P) _ refl = subst (λ q → Right (tell-found a (snd q)) o) (sym (found-verdict k m t P))
    (by _ (verdict-at k m t P) (cut-at k m t P))
    where
    o = search m [] (guard-at t P)
    a = look r g t P (sum-keys true P) (same-sum-keys true P) [] n
    by : (v : Verdict) → Right v o → ((e : Assignment) → _ → (y : Why) → v ≡ unknown y → status o ≡ cut) → Right (tell-found a v) o
    by (it-is s)   q h = q
    by (unknown y) q h = on a
      where
      on : (a : Reply (A-witness [] P)) → Right (tell-found a (unknown y)) o
      on (a-path (e , _ , w) _) = sym (h e w y refl)
      on (none _ _)             = tt
      on stopped                = tt

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    private
      w = route-after δ (route o s γ)
      T = tree-after δ (tree o s γ)
      same = same-search δ m (tree o s γ)

    ask-hunted-list : fst (ask-hunted k m n r g o s γ δ) ≡ answers (search m δ (tree o s γ))
    ask-hunted-list = trans (hunted-list w T (fits-after o s γ δ)) (sym (cong answers same))

    ask-hunted-right : Right (snd (ask-hunted k m n r g o s γ δ)) (search m δ (tree o s γ))
    ask-hunted-right = subst (Right (snd (ask-hunted k m n r g o s γ δ))) (sym same) (hunted-right w T (fits-after o s γ δ))

    -- Answers, order, repetitions and status
    settle-hunted-right : settle-hunted k m n r g o s γ δ ≡ search m δ (tree o s γ)
    settle-hunted-right = settle-right (ask-hunted k m n r g o s γ δ) (search m δ (tree o s γ)) ask-hunted-list ask-hunted-right

-- Without a probe nothing is added to the one search.
no-probe : (k m r : Nat) (g : Assignment) (w : Route) (T : Tree (Nat × Nat)) → hunted k m 0 r g w T ≡ one-search k m w T
no-probe k m r g plain           T = refl
no-probe k m r g (hints-for t P) T = by (one-search k m (hints-for t P) T)
  where
  by : (q : List (Nat × Nat) × Verdict) → all-found {X = A-witness [] P} stopped q ≡ q
  by (xs , it-is s)   = refl
  by (xs , unknown y) = refl
