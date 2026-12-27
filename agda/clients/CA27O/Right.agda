{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O: the repaired list against the client that is installed. Everything is about
-- `CA19F.Client` and uses its theorems, `CA19F.ClientRight`.
module CA27O.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Client as Client
import CA19F.ClientRight as ClientRight
open import CA20F.Judge using (Verdict; it-is; unknown; Right)
open import CA20F.Use using (Evidence; all-draws; the-sum's)
open import CA22O.Use using (Indexes; gathering; solver; sum-keys; counted; made-on)
open import CA23Q.Use using (told-late; settled-late)
open import CA25A.Right using (without-reason)
open import CA25A.Use using (led-by)
open import CA26O.Use using (leader; quick-led; whole-led; ask-quick-led; ask-led)
import CA26O.Right as Led
open import CA27O.Use

------------------------------------------------------------------------
-- 1. However the first key is found, the solver has the same list and the reply is the same.

same-list : (r : Recovery) (x : Indexes) (P : Point) (ks : List ID) → led-by (first-of r P) ks ≡ led-by (leader (gathering x) P) ks
same-list r x P ks = trans (by r) (sym (Led.leader-right (gathering x) P ks))
  where
  by : (r : Recovery) → led-by (first-of r P) ks ≡ led-by (keys-of P) ks
  by from-list = refl
  by by-walk   = Led.leader-right false P ks
  by by-index  = Led.leader-right true P ks

same-quick : (k m : Nat) (r : Recovery) (x : Indexes) (v : Evidence) (w : Route) (T : Tree (Nat × Nat)) → quick-from k m r x v w T ≡ quick-led k m x v w T
same-quick k m r x v plain           T = refl
same-quick k m r x v (hints-for t P) T = cong (λ ls → told-late m (counted (gathering x) v P ks) (made-on k m (solver x) ls t P)) (same-list r x P ks)
  where ks = sum-keys (gathering x) P

same-whole : (k m : Nat) (r : Recovery) (x : Indexes) (v : Evidence) (w : Route) (T : Tree (Nat × Nat)) → whole-from k m r x v w T ≡ whole-led k m x v w T
same-whole k m r x v plain           T = refl
same-whole k m r x v (hints-for t P) T = cong (λ ls → settled-late m (counted (gathering x) v P ks) (made-on k m (solver x) ls t P)) (same-list r x P ks)
  where ks = sum-keys (gathering x) P

------------------------------------------------------------------------
-- 2. What a user of the installed client gets

-- The second reply says at least what the first one says: the same answers, and each status
-- that was told.
record Refines (old : List (Nat × Nat) × Told) (new : List (Nat × Nat) × Verdict) : Set where
  field
    same-answers : fst new ≡ fst old
    keeps        : (w : Status) → snd old ≡ told-is w → snd new ≡ it-is w
open Refines public

module _ (k m : Nat) (r : Recovery) (x : Indexes)
         {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  reply : Evidence → List (Nat × Nat) × Verdict
  reply v = quick-from k m r x v (route o s γ) (tree o s γ)

  settled-reply : Evidence → Outcome (Nat × Nat)
  settled-reply v = whole-from k m r x v (route o s γ) (tree o s γ)

  private
    reference = search m [] (tree o s γ)
    is-led : (v : Evidence) → reply v ≡ ask-quick-led k m x v o s γ
    is-led v = same-quick k m r x v (route o s γ) (tree o s γ)

  -- The exact mode: without its reason the reply is the installed client's.
  exact-mode : without-reason k m (reply all-draws) ≡ Client.ask-quick k m o s γ
  exact-mode = trans (cong (without-reason k m) (is-led all-draws))
    (trans (Led.exact-reply k m o s γ x) (sym (ClientRight.same-quick k m o s γ)))

  -- The improved mode: nothing that the installed client tells is lost.
  improved-mode : Refines (Client.ask-quick k m o s γ) (reply the-sum's)
  improved-mode .same-answers = trans (cong fst (is-led the-sum's)) (trans (Led.answers-right k m o s γ x the-sum's) (sym (ClientRight.answers-right k m o s γ)))
  improved-mode .keeps w h    = trans (cong snd (is-led the-sum's)) (Led.nothing-lost k m o s γ x w (trans (sym (cong snd (ClientRight.same-quick k m o s γ))) h))

  -- What it tells more is right, and so is all the rest.
  reply-right : (v : Evidence) → Right (snd (reply v)) reference
  reply-right v = carry (sym (cong snd (is-led v))) (Led.verdict-right k m o s γ x v)
    where
    carry : {a b : Verdict} → a ≡ b → Right a reference → Right b reference
    carry refl h = h

  -- If both tell a status, it is one status.
  never-against : (w u : Status) → snd (Client.ask-quick k m o s γ) ≡ told-is w → snd (reply the-sum's) ≡ it-is u → w ≡ u
  never-against w u h g = cong status-in (trans (sym (improved-mode .keeps w h)) g)
    where
    status-in : Verdict → Status
    status-in (it-is a)   = a
    status-in (unknown _) = w

  -- Settled, there is no difference, in either mode.
  settled-same : (v : Evidence) → settled-reply v ≡ Client.ask k m o s γ
  settled-same v = trans (same-whole k m r x v (route o s γ) (tree o s γ)) (trans (Led.outcome-right k m o s γ x v) (sym (ClientRight.outcome-right k m o s γ)))
