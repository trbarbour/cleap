{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P: every handle answers every sequence of demands as the installed client does
-- when it is asked anew for each. What was told at once stays as it was, also after the
-- outcome is settled.
module CA26P.Right where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst; sym)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip; Told; not-known; it-is)
open import CA19F.Client using (Offer; Route; hints-for; plain; route; tree; quick; whole; ask-quick; ask)
import CA19F.ClientRight as Installed
open import CA19F.Program using (Point)
open import CA20F.Judge using (Priced; why)
open import CA22L.Judge using (has-fuel)
open import CA22O.Search
open import CA22O.Use using (draw-keys; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late; says-late; settle-late)
open import CA24P.Package using (without-reason)
open import CA25C.Session using (Kept; quick-of; final-of; verdict-of; status-of; decide; keep-made; keep-outcome)
open import CA26P.Session

private
  -- CA25C's lemmas for these are private.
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

  quick-kept : (r : Route) (T : Tree (Nat × Nat)) → quick-from (keep k m r T) ≡ quick k m r T
  quick-kept (hints-for t P) T = cong without-reason (quick-made k m (just (draw-keys true P)) (made-on k m true (draw-keys true P) t P))
  quick-kept plain           T = cong without-reason (quick-plain k m (search m [] T))

  final-kept : (r : Route) (T : Tree (Nat × Nat)) → final-of (keep k m r T) ≡ whole k m r T
  final-kept (hints-for t P) T = final-made k m (just (draw-keys true P)) (made-on k m true (draw-keys true P) t P)
  final-kept plain           T = final-plain k m (search m [] T)

-- What is asked later doesn't change a reply, and neither does what was asked before.
serve-after : (K : Kept) (ds es : List Demand) → serve-kept K (ds ++ es) ≡ serve-kept K ds ++ serve-kept K es
serve-after K []       es = refl
serve-after K (d ∷ ds) es = cong (answer K d ∷_) (serve-after K ds es)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (h : Handle k m o s γ) where

  private
    r = route o s γ
    T = tree o s γ
    reference = search m [] T

  same-quick : quick-now h ≡ ask-quick k m o s γ
  same-quick = trans (cong quick-from (genuine h)) (quick-kept k m r T)

  same-final : final h ≡ ask k m o s γ
  same-final = trans (cong final-of (genuine h)) (final-kept k m r T)

  same-replies : (ds : List Demand) → serve h ds ≡ each-alone k m o s γ ds
  same-replies []             = refl
  same-replies (quickly ∷ ds) = both-parts (cong told same-quick) (same-replies ds)
  same-replies (finally ∷ ds) = both-parts (cong settled-as same-final) (same-replies ds)

  -- After any demands, settlements among them, the quick reply is the one of the start.
  quick-stays : (ds : List Demand) → serve h (ds ++ quickly ∷ []) ≡ serve h ds ++ told (ask-quick k m o s γ) ∷ []
  quick-stays ds = trans (serve-after (results h) ds (quickly ∷ [])) (cong (λ q → serve h ds ++ told q ∷ []) same-quick)

  -- And settling again settles alike.
  settles-alike : (ds : List Demand) → serve h (ds ++ finally ∷ []) ≡ serve h ds ++ settled-as (ask k m o s γ) ∷ []
  settles-alike ds = trans (serve-after (results h) ds (finally ∷ [])) (cong (λ w → serve h ds ++ settled-as w ∷ []) same-final)

  -- All replies are right for the ordinary search.
  answers-kept : fst (quick-now h) ≡ answers reference
  answers-kept = trans (cong fst same-quick) (Installed.answers-right k m o s γ)

  told-kept : Installed.Right (snd (quick-now h)) reference
  told-kept = subst (λ q → Installed.Right (snd q) reference) (sym same-quick) (Installed.told-right k m o s γ)

  outcome-kept : final h ≡ reference
  outcome-kept = trans same-final (Installed.outcome-right k m o s γ)

-- Two handles for the same inputs can't be told apart.
any-handle : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} {k m : Nat} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ} (h j : Handle k m o s γ) → results h ≡ results j
any-handle h j = trans (genuine h) (sym (genuine j))
