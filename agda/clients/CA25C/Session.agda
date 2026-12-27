{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C: one report for the quick question and the final one. A handle belongs to a
-- query with its supply and arguments, a budget, a fuel, a choice of the indexes and the
-- evidence. All of these are in its type, so a handle can't be used for another query, and
-- it has a proof that what it keeps is what these inputs give.
--
-- What it keeps are the answers and what is known of the status, not yet computed, over one
-- report of CA23Q's search and one test. When both are, the report isn't needed any more.
module CA25C.Session where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip)
open import CA19F.Program using (Point)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Verdict; it-is; unknown; Priced; Why; why)
open import CA20F.Use using (Evidence)
open import CA22L.Judge using (has-fuel; settle-each)
open import CA22O.Search
open import CA22O.Use
open import CA23Q.Use

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- What is known of the status. It is one value for the verdict and the settled status: so
-- settling first also makes the verdict, and then only the settling itself holds the skipped
-- subtrees. With two values, a verdict that nobody has asked for yet would keep them all
-- (`Controls.keep-apart`).
data Decided : Set where
  known     : Status → Decided
  to-settle : Why → (settled : Status) → Decided

verdict-of : Decided → Verdict
verdict-of (known s)       = it-is s
verdict-of (to-settle y _) = unknown y

status-of : Decided → Status
status-of (known s)       = s
status-of (to-settle _ s) = s

data Kept : Set where
  kept : (answers : List (Nat × Nat)) (decided : Decided) → Kept

quick-of : Kept → List (Nat × Nat) × Verdict
quick-of (kept xs d) = xs , verdict-of d

final-of : Kept → Outcome (Nat × Nat)
final-of (kept xs d) = outcome xs (status-of d)

module _ {n : Nat} where

  decide-if : Bool → Why → List (Skip n (Nat × Nat)) → Decided
  decide-if true  y us = known exhausted
  decide-if false y us = to-settle y (settle-each us)

  -- As CA23Q's `says-late`, and the settling, if it is needed, for later
  decide : Status → List (Skip n (Nat × Nat)) → Bool → Why → Decided
  decide cut       us         b y = known cut
  decide exhausted []         b y = known exhausted
  decide exhausted us@(_ ∷ _) b y = decide-if b y us

  keep-with : Why → Made n (Nat × Nat) → Bool → Kept
  keep-with y (made xs w us) b = kept xs (decide w us b y)

module _ (k m : Nat) where

  keep-made : {n : Nat} → Priced → Made n (Nat × Nat) → Kept
  keep-made js R = once (keep-with (why js) R) (has-fuel js m)

  keep-on : Indexes → Evidence → Nat → Point → List ID → Kept
  keep-on x v t P ks = once (keep-made (counted (gathering x) v P ks)) (made-on k m (solver x) ks t P)

  -- Without a package the ordinary search is the report, and its status is known.
  keep-outcome : Outcome (Nat × Nat) → Kept
  keep-outcome (outcome xs s) = kept xs (known s)

  keep : Indexes → Evidence → Route → Tree (Nat × Nat) → Kept
  keep x v (hints-for t P) T = once (keep-on x v t P) (sum-keys (gathering x) P)
  keep x v plain           T = once keep-outcome (search m [] T)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  record Handle (k m : Nat) (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) : Set where
    constructor handle
    field
      results : Kept
      genuine : results ≡ keep k m x v (route o s γ) (tree o s γ)
  open Handle public

  open-session : (k m : Nat) (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Handle k m x v o s γ
  open-session k m x v o s γ = handle (keep k m x v (route o s γ) (tree o s γ)) refl

  module _ {k m : Nat} {x : Indexes} {v : Evidence} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ} where

    quick-now : Handle k m x v o s γ → List (Nat × Nat) × Verdict
    quick-now h = quick-of (results h)

    final : Handle k m x v o s γ → Outcome (Nat × Nat)
    final h = final-of (results h)

------------------------------------------------------------------------
-- Any number of requests, in any order. `serve` asks one handle. `each-alone` asks CA23Q
-- again for each request.

data Demand : Set where
  answers-only verdict-only quickly finally : Demand

data Reply : Set where
  the-answers : List (Nat × Nat) → Reply
  the-verdict : Verdict → Reply
  both-told   : List (Nat × Nat) × Verdict → Reply
  settled-as  : Outcome (Nat × Nat) → Reply

-- Each kind of reply, from what can be asked quickly and what can be settled
reply : Demand → List (Nat × Nat) × Verdict → Outcome (Nat × Nat) → Reply
reply answers-only q o = the-answers (fst q)
reply verdict-only q o = the-verdict (snd q)
reply quickly      q o = both-told q
reply finally      q o = settled-as o

serve-kept : Kept → List Demand → List Reply
serve-kept K []       = []
serve-kept K (d ∷ ds) = reply d (quick-of K) (final-of K) ∷ serve-kept K ds

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  serve : {k m : Nat} {x : Indexes} {v : Evidence} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ} → Handle k m x v o s γ → List Demand → List Reply
  serve h ds = serve-kept (results h) ds

  each-alone : (k m : Nat) (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → List Demand → List Reply
  each-alone k m x v o s γ []       = []
  each-alone k m x v o s γ (d ∷ ds) = reply d (ask-quick-one k m x v o s γ) (ask-one k m x v o s γ) ∷ each-alone k m x v o s γ ds
