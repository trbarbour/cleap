{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B: every handle answers every sequence of demands as its own client does when it
-- is asked anew for each. The quick reply stays as it was, also after the outcome is settled.
-- Beside the default client a handle of the improved one loses no status.
module CA29B.Right where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst; sym)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip; it-is)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Client as Client
import CA19F.ClientRight as Client-right
import CA19F.Improved as Improved
import CA19F.ImprovedRight as Improved-right
open import CA19F.Right using (Right)
open import CA20F.Judge using (Priced; why)
open import CA22L.Judge using (has-fuel)
open import CA22O.Search
open import CA22O.Use using (sum-keys; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late; says-late; settle-late)
open import CA24P.Package using (without-reason)
open import CA25A.Use using (led-by)
open import CA25C.Session using (Kept; quick-of; final-of; verdict-of; status-of; decide; keep-made; keep-outcome)
open import CA26O.Use using (leader)
import CA26P.Right as Installed
open import CA29B.Session

private
  -- As in CA26P, where these are private too
  same-verdict : {n : Nat} (w : Status) (us : List (Skip n (Nat × Nat))) (b : Bool) (js : Priced) → verdict-of (decide w us b (why js)) ≡ says-late w us b (why js)
  same-verdict cut       us      b     js = refl
  same-verdict exhausted []      b     js = refl
  same-verdict exhausted (_ ∷ _) true  js = refl
  same-verdict exhausted (_ ∷ _) false js = refl

  same-status : {n : Nat} (w : Status) (us : List (Skip n (Nat × Nat))) (b : Bool) (js : Priced) → status-of (decide w us b (why js)) ≡ both w (settle-late us b)
  same-status cut       us      b     js = refl
  same-status exhausted []      b     js = refl
  same-status exhausted (_ ∷ _) true  js = refl
  same-status exhausted (_ ∷ _) false js = refl

  quick-made : {n : Nat} (k m : Nat) (js : Priced) (R : Made n (Nat × Nat)) → quick-of (keep-made k m js R) ≡ told-late m js R
  quick-made k m js (made xs w us) = cong (xs ,_) (same-verdict w us (has-fuel js m) js)

  final-made : {n : Nat} (k m : Nat) (js : Priced) (R : Made n (Nat × Nat)) → final-of (keep-made k m js R) ≡ settled-late m js R
  final-made k m js (made xs w us) = cong (outcome xs) (same-status w us (has-fuel js m) js)

  quick-plain : (k m : Nat) (o : Outcome (Nat × Nat)) → quick-of (keep-outcome k m o) ≡ from-outcome o
  quick-plain k m (outcome xs s) = refl

  final-plain : (k m : Nat) (o : Outcome (Nat × Nat)) → final-of (keep-outcome k m o) ≡ o
  final-plain k m (outcome xs s) = refl

  both-parts : {a b : Reply} {as bs : List Reply} → a ≡ b → as ≡ bs → _≡_ {A = List Reply} (a ∷ as) (b ∷ bs)
  both-parts refl refl = refl

module _ (k m : Nat) where

  quick-kept : (r : Route) (T : Tree (Nat × Nat)) → quick-from (keep k m improved r T) ≡ Improved.quick k m r T
  quick-kept (hints-for t P) T = cong without-reason (quick-made k m (just ks) (made-on k m true (led-by (leader true P) ks) t P))
    where ks = sum-keys true P
  quick-kept plain           T = cong without-reason (quick-plain k m (search m [] T))

  final-kept : (r : Route) (T : Tree (Nat × Nat)) → final-of (keep k m improved r T) ≡ Improved.whole k m r T
  final-kept (hints-for t P) T = final-made k m (just ks) (made-on k m true (led-by (leader true P) ks) t P)
    where ks = sum-keys true P
  final-kept plain           T = final-plain k m (search m [] T)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  private
    r = route o s γ
    T = tree o s γ
    reference = search m [] T

  module _ {p : Policy} (h : Handle p k m o s γ) where

    same-quick : quick-now h ≡ quick-of-client k m o s γ p
    same-quick = trans (cong quick-from (genuine h)) (by p)
      where
      by : (p : Policy) → quick-from (keep k m p r T) ≡ quick-of-client k m o s γ p
      by standard = Installed.quick-kept k m r T
      by improved = quick-kept k m r T

    same-final : final h ≡ final-of-client k m o s γ p
    same-final = trans (cong final-of (genuine h)) (by p)
      where
      by : (p : Policy) → final-of (keep k m p r T) ≡ final-of-client k m o s γ p
      by standard = Installed.final-kept k m r T
      by improved = final-kept k m r T

    -- Every history
    same-replies : (ds : List Demand) → serve h ds ≡ each-alone k m o s γ p ds
    same-replies []             = refl
    same-replies (quickly ∷ ds) = both-parts (cong told same-quick) (same-replies ds)
    same-replies (finally ∷ ds) = both-parts (cong settled-as same-final) (same-replies ds)

    -- After any demands, settlements among them, the quick reply is the one of the start.
    quick-stays : (ds : List Demand) → serve h (ds ++ quickly ∷ []) ≡ serve h ds ++ told (quick-of-client k m o s γ p) ∷ []
    quick-stays ds = trans (Installed.serve-after (results h) ds (quickly ∷ [])) (cong (λ q → serve h ds ++ told q ∷ []) same-quick)

    settles-alike : (ds : List Demand) → serve h (ds ++ finally ∷ []) ≡ serve h ds ++ settled-as (final-of-client k m o s γ p) ∷ []
    settles-alike ds = trans (Installed.serve-after (results h) ds (finally ∷ [])) (cong (λ w → serve h ds ++ settled-as w ∷ []) same-final)

    -- Right for the ordinary search
    answers-kept : fst (quick-now h) ≡ answers reference
    answers-kept = trans (cong fst same-quick) (by p)
      where
      by : (p : Policy) → fst (quick-of-client k m o s γ p) ≡ answers reference
      by standard = Client-right.answers-right k m o s γ
      by improved = Improved-right.answers-right k m o s γ

    told-kept : Right (snd (quick-now h)) reference
    told-kept = subst (λ q → Right (snd q) reference) (sym same-quick) (by p)
      where
      by : (p : Policy) → Right (snd (quick-of-client k m o s γ p)) reference
      by standard = Client-right.told-right k m o s γ
      by improved = Improved-right.told-right k m o s γ

    outcome-kept : final h ≡ reference
    outcome-kept = trans same-final (by p)
      where
      by : (p : Policy) → final-of-client k m o s γ p ≡ reference
      by standard = Client-right.outcome-right k m o s γ
      by improved = Improved-right.outcome-right k m o s γ

  -- The final outcome is the same for both clients. So it can't show whose handle it was.
  final-coincides : {p q : Policy} (h : Handle p k m o s γ) (j : Handle q k m o s γ) → final h ≡ final j
  final-coincides h j = trans (outcome-kept h) (sym (outcome-kept j))

  -- What a handle of the default client tells at once, one of the improved client tells too.
  nothing-lost : (h : Handle standard k m o s γ) (j : Handle improved k m o s γ) (w : Status) → snd (quick-now h) ≡ it-is w → snd (quick-now j) ≡ it-is w
  nothing-lost h j w e = trans (cong snd (same-quick j)) (Improved-right.nothing-lost k m o s γ w (trans (sym (cong snd (same-quick h))) e))

  -- Two handles for the same client and inputs can't be told apart.
  any-handle : {p : Policy} (h j : Handle p k m o s γ) → results h ≡ results j
  any-handle h j = trans (genuine h) (sym (genuine j))
