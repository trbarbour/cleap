{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35A: CA34Q's names for answers about CA19F's `bundle`, given to a client that settles.
-- The client is CA31B's `settle-tried`. It takes decisions, for any offer, makes one pruned
-- report, and settles the status from what the report skipped. The installed CA19F.Client takes
-- no decisions, and CA19F.Certified's `ask-chain-after` takes them for chains only, which
-- `bundle` isn't.
module CA35A.Settling where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Kics.Examples using (upToᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; checked; ordinary; Package; hints-for; route; route-for; tree)
open import CA19F.Program using (Point; at-test)
open import CA19F.Queries using (bundle-offer)
open import CA20F.Judge using (Verdict; it-is; Right)
open import CA28O.Preset using (route-after; resolve-point)
open import CA28O.Right using (tried-after-right)
open import CA28O.Use using (ask-tried-after)
import CA31B.Right as Settled
open import CA31B.Settle using (settle-tried)
open import CA31Q.Join using (ask-joined)
open import CA31Q.Right using (ask-joined-right)
open import CA34A.Asked using (expected) renaming (Said to Answers)
open import CA34A.Bundle using (x-at; y-at; z-at)
open import CA34P.Right using (read-back)
open import CA34Q.Mapped using (numbers; derived-names; derived)

------------------------------------------------------------------------
-- 1. Any way to answer after decisions that gives the ordinary search's outcome gives CA34A's
-- loops, once it gets the derived names. Rows, their order, repetitions and the status.

module _ (b t c fuel : Nat) (s : Supply) where

  Faithful : (Decisions → Outcome (Nat × Nat)) → Set
  Faithful f = (δ : Decisions) → f δ ≡ search fuel δ (tree bundle-offer s (numbers b t c))

  through : (f : Decisions → Outcome (Nat × Nat)) → Faithful f → (l : Answers) → f (derived-names s b t c l) ≡ expected l b t c fuel
  through f h l = trans (h (derived-names s b t c l)) (derived l b t c fuel s)

------------------------------------------------------------------------
-- 2. The settled client. `k` is the solver's budget and `p` the path that it tries.

  module _ (k : Nat) (p : Assignment) (l : Answers) where

    settled : Outcome (Nat × Nat)
    settled = settle-tried k fuel bundle-offer s (numbers b t c) (derived-names s b t c l) p

    settled-right : settled ≡ expected l b t c fuel
    settled-right = through (λ δ → settle-tried k fuel bundle-offer s (numbers b t c) δ p)
      (λ δ → Settled.tried-settled k fuel bundle-offer s (numbers b t c) δ p) l

    -- What is known before anything is settled: the same rows, and a verdict that may be open
    quick : List (Nat × Nat) × Verdict
    quick = ask-tried-after k fuel bundle-offer s (numbers b t c) (derived-names s b t c l) p

    quick-rows : fst quick ≡ answers (expected l b t c fuel)
    quick-rows = trans (fst (tried-after-right bundle-offer s (numbers b t c) k fuel (derived-names s b t c l) p)) (cong answers (derived l b t c fuel s))

    quick-right : Right (snd quick) (expected l b t c fuel)
    quick-right = subst (Right (snd quick)) (derived l b t c fuel s) (snd (tried-after-right bundle-offer s (numbers b t c) k fuel (derived-names s b t c l) p))

    -- So a status that is told quickly is the settled one. An open one says nothing.
    told-is-settled : (w : Status) → snd quick ≡ it-is w → w ≡ status settled
    told-is-settled w e = trans (subst (λ v → Right v (expected l b t c fuel)) e quick-right) (sym (cong status settled-right))

    -- CA31Q's client, which looks for a path itself, with n probes of r keys
    hunting : (n r : Nat) → Outcome (Nat × Nat)
    hunting n r = ask-joined k fuel n r p bundle-offer s (numbers b t c) (derived-names s b t c l)

    hunting-right : (n r : Nat) → hunting n r ≡ expected l b t c fuel
    hunting-right n r = through (λ δ → ask-joined k fuel n r p bundle-offer s (numbers b t c) δ)
      (λ δ → ask-joined-right k fuel n r p bundle-offer s (numbers b t c) δ) l

-- The outcome depends on the answers, the numbers and the fuel, and on nothing else.
same-reply : (l : Answers) (b t c fuel : Nat) (s s′ : Supply) (k k′ : Nat) (p p′ : Assignment) → settled b t c fuel s k p l ≡ settled b t c fuel s′ k′ p′ l
same-reply l b t c fuel s s′ k k′ p p′ = trans (settled-right b t c fuel s k p l) (sym (settled-right b t c fuel s′ k′ p′ l))

------------------------------------------------------------------------
-- 3. The route is the generated one: the offer has a package, its target is read as t, and the
-- solver gets the three draws. The answers are taken in them before the search begins.

Has-package : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Set
Has-package (checked _)  = ⊤
Has-package (ordinary _) = ⊥

package-of : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) → Has-package o → Package e f
package-of (checked p)  _ = p
package-of (ordinary _) h = ⊥-elim h

module _ (s : Supply) (b t c : Nat) where

  X Y Z : Natᴸ
  X = upToᴸ (x-at s) (numᴸ b)
  Y = upToᴸ (y-at s) X
  Z = upToᴸ (z-at s) (numᴸ c)

  the-test : Point
  the-test = at-test (Package.program (package-of bundle-offer tt)) s (numbers b t c)

  the-route : route bundle-offer s (numbers b t c) ≡ hints-for t the-test
  the-route = cong (λ n → route-for n the-test) (read-back t)

  Drawn : Ctx
  Drawn = ∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat

  in-scope : Point.scope the-test ≡ Drawn
  in-scope = refl

  its-draws : _≡_ {A = Envᴸ Drawn} (Point.numbers the-test) (((numbers b t c , X) , Y) , Z)
  its-draws = refl

  -- With the answers taken: still a route with hints, and with the same target
  route-taken : (l : Answers) → route-after (derived-names s b t c l) (route bundle-offer s (numbers b t c)) ≡ hints-for t (resolve-point (derived-names s b t c l) the-test)
  route-taken l = cong (route-after (derived-names s b t c l)) the-route
