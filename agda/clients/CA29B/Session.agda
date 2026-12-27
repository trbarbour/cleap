{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B: CA26P's private handle, also for the client with the improved key list,
-- `CA19F.Improved`. One report answers the quick question and the final one, any number of
-- times and in any order.
--
-- Which client a handle belongs to is in its type, beside the query, its supply and
-- arguments, the budget and the fuel. Both clients settle alike, but they don't tell the
-- same at once. So a handle of one must not answer for the other.
module CA29B.Session where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told)
import CA19F.Client as Client
import CA19F.Improved as Improved
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA22O.Use using (sum-keys; made-on)
open import CA25A.Use using (led-by)
open import CA25C.Session using (Kept; final-of; keep-made; keep-outcome)
open import CA26O.Use using (leader)
import CA26P.Session as Installed
open import CA26P.Session public using (Demand; quickly; finally; Reply; told; settled-as; quick-from; serve-kept)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

data Policy : Set where
  standard : Policy   -- CA19F.Client, the default
  improved : Policy   -- CA19F.Improved, offered by name

module _ (k m : Nat) where

  -- The solver gets the sum's keys behind the first key of all draws. The status is judged
  -- by the sum's keys alone.
  keep-keys : Nat → Point → List ID → Kept
  keep-keys t P ks = once (keep-made k m (just ks)) (made-on k m true (led-by (leader true P) ks) t P)

  keep : Policy → Route → Tree (Nat × Nat) → Kept
  keep standard r               T = Installed.keep k m r T
  keep improved (hints-for t P) T = once (keep-keys t P) (sum-keys true P)
  keep improved plain           T = once (keep-outcome k m) (search m [] T)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  record Handle (p : Policy) (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) : Set where
    constructor handle
    field
      results : Kept
      genuine : results ≡ keep k m p (route o s γ) (tree o s γ)
  open Handle public

  open-session : (p : Policy) (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Handle p k m o s γ
  open-session p k m o s γ = handle (keep k m p (route o s γ) (tree o s γ)) refl

  -- A handle of step CA26P is one for the default client.
  adopt : {k m : Nat} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ} → Installed.Handle k m o s γ → Handle standard k m o s γ
  adopt h = handle (Installed.results h) (Installed.genuine h)

  module _ {p : Policy} {k m : Nat} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ} where

    quick-now : Handle p k m o s γ → List (Nat × Nat) × Told
    quick-now h = quick-from (results h)

    final : Handle p k m o s γ → Outcome (Nat × Nat)
    final h = final-of (results h)

    serve : Handle p k m o s γ → List Demand → List Reply
    serve h ds = serve-kept (results h) ds

  module _ (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    -- What the two clients reply
    quick-of-client : Policy → List (Nat × Nat) × Told
    quick-of-client standard = Client.ask-quick k m o s γ
    quick-of-client improved = Improved.ask-quick k m o s γ

    final-of-client : Policy → Outcome (Nat × Nat)
    final-of-client standard = Client.ask k m o s γ
    final-of-client improved = Improved.ask k m o s γ

    -- A client, asked again for each demand
    alone : Policy → Demand → Reply
    alone p quickly = told (quick-of-client p)
    alone p finally = settled-as (final-of-client p)

    each-alone : Policy → List Demand → List Reply
    each-alone p []       = []
    each-alone p (d ∷ ds) = alone p d ∷ each-alone p ds
