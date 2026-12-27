{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q, what holds of the proposal, for every offer, solver budget, fuel and all
-- decisions before it. `answers-right`, `told-right` and `outcome-right` have the names and
-- types that they have in CA19F.ClientRight, so a user's proof goes over with the import.
module CA29Q.ProposalRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import CA10D.Agreement using (newest; decided-newest)
open import CA15E.Prune using (Skip; found) renaming (it-is to told-is)
open import CA15E.Assignments using (same-key)
open import CA18B.Hints using (size)
open import CA18B.Justified using (erased)
open import CA18B.Numbers using (at-most-true)
import CA19F.Client as Client
import CA19F.Improved as Improved
import CA19F.ImprovedRight as ImprovedRight
open import CA19F.Program
open import CA19F.Right public using (Right)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; judge) renaming (Right to Right-verdict)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's)
open import CA22L.Cost using (price-at-first)
open import CA22L.Judge using (has-fuel)
open import CA22O.Right using (same-sum-keys; same-made)
open import CA22O.Search using (Made; made; kept-of)
open import CA22O.Use using (sum-keys; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late; says-late)
open import CA24P.Package using (both-indexes; without-reason; forget)
open import CA25A.Use using (led-by; safe-keys)
open import CA26O.Right using (leader-right; module AnyList) renaming (same-quick to led-quick)
open import CA26O.Use using (leader)
open import CA27B.Chains
open import CA27B.Right using (Through; guard-at; sum-paid)
open import CA27O.Right using (same-quick)
open import CA27O.Use using (by-index; quick-from)
open import CA28O.Chains using (point-after)
open import CA28O.Preset
open import CA28O.PresetRight using (same-search; after-guard)
open import CA28O.Right using (Fits; fits)
open import CA28O.Way
open import CA29Q.Proposal

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. Trying the path, whatever the reply is about

private
  same-pair : {xs ys : List (Nat × Nat)} {a b : Status} → xs ≡ ys → a ≡ b → outcome xs a ≡ outcome ys b
  same-pair refl refl = refl

module _ (r : Route) where

  refined-list : (q : List (Nat × Nat) × Verdict) → fst (refined r q) ≡ fst q
  refined-list (xs , it-is s)   = refl
  refined-list (xs , unknown w) = refl

  -- If a good path makes "cut" right, the refined reply is right, and known.
  module _ (o : Outcome (Nat × Nat)) where

    refined-right : (q : List (Nat × Nat) × Verdict) → Right-verdict (snd q) o → (Along-route all-on r → (w : Why) → snd q ≡ unknown w → status o ≡ cut) → Right-verdict (snd (refined r q)) o
    refined-right (xs , it-is s)   h c = h
    refined-right (xs , unknown w) h c = by (along-route? all-on r)
      where
      by : (d : Decided (Along-route all-on r)) → Right-verdict (if-good d (unknown w)) o
      by (inl p) = sym (c p w refl)
      by (inr _) = tt

    refined-known : (q : List (Nat × Nat) × Verdict) → Along-route all-on r → Right-verdict (snd (refined r q)) o → snd (refined r q) ≡ it-is (status o)
    refined-known (xs , it-is s)   p h = cong it-is h
    refined-known (xs , unknown w) p h = by (along-route? all-on r) h
      where
      by : (d : Decided (Along-route all-on r)) → Right-verdict (if-good d (unknown w)) o → if-good d (unknown w) ≡ it-is (status o)
      by (inl _) h = cong it-is h
      by (inr n) h = ⊥-elim (n p)

    settled-right : (q : List (Nat × Nat) × Verdict) (x : Outcome (Nat × Nat)) → fst q ≡ answers o → Right-verdict (snd q) o → x ≡ o → settled-by q x ≡ o
    settled-right (xs , it-is s)   x l h e = same-pair l h
    settled-right (xs , unknown _) x l h e = e

------------------------------------------------------------------------
-- 2. A query at its test

module _ (k m t : Nat) (P : Point) where

  private
    module A = AnyList k m t P (safe-keys P)
    r = hints-for t P
    T = guard-at t P
    js = support P
    E = erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) (safe-keys P)
    verdict = judge (just js) A.R

  -- The one search of CA19F.Improved, as CA20F describes it
  its-reply : quick-from k m by-index both-indexes the-sum's r T ≡ (found A.R , verdict)
  its-reply = trans (same-quick k m by-index both-indexes the-sum's r T) (led-quick k m both-indexes the-sum's r T)

  list-at : found A.R ≡ answers (search m [] T)
  list-at = trans A.answers-are (cong (λ T → answers (search m [] T)) E)

  verdict-at : Right-verdict verdict (search m [] T)
  verdict-at = subst (λ T → Right-verdict verdict (search m [] T)) E (A.verdict-is the-sum's)

  private
    late : told-late m (just js) (kept-of A.R) ≡ (found A.R , verdict)
    late = A.told-once the-sum's

    never : {n : Nat} {us : List (Skip n (Nat × Nat))} (s : Status) (b : Bool) (y w : Why) → b ≡ true → says-late s us b y ≡ unknown w → ⊥
    never            cut       b    y w e ()
    never {us = []}    exhausted b    y w e ()
    never {us = _ ∷ _} exhausted true y w e ()
    never {us = _ ∷ _} exhausted false y w () h

    -- If the status isn't known, the fuel is less than the price.
    no-fuel : (M : Made (size (safe-keys P)) (Nat × Nat)) (w : Why) → snd (told-late m (just js) M) ≡ unknown w → has-fuel (just js) m ≡ true → ⊥
    no-fuel (made _ s us) w u f = never s (has-fuel (just js) m) _ w f u

  -- A search that ends would have paid it.
  cut-at : Through [] all-on P → (w : Why) → verdict ≡ unknown w → status (search m [] T) ≡ cut
  cut-at h w u = by (status (search m [] T)) refl
    where
    by : (c : Status) → status (search m [] T) ≡ c → c ≡ cut
    by cut       _ = refl
    by exhausted x = ⊥-elim (no-fuel (kept-of A.R) w (trans (cong snd late) u)
      (at-most-true (size js) m (subst (_≤ m) (price-at-first js) (sum-paid t P m [] all-on (λ _ _ ()) h (subst Exhausted (sym x) tt)))))

  private
    body : List ID → Outcome (Nat × Nat)
    body ks = let M = made-on k m true (led-by (leader true P) ks) t P in settled-by (refined r (told-late m (just ks) M)) (settled-late m (just ks) M)

    on : {n : Nat} → Made n (Nat × Nat) → Outcome (Nat × Nat)
    on M = settled-by (refined r (told-late m (just js) M)) (settled-late m (just js) M)

  whole-at : whole k m r T ≡ search m [] T
  whole-at = trans (cong body (same-sum-keys true P))
    (trans (cong on (same-made k m true (led-by (leader true P) js) t P))
    (trans (cong (λ ks → on (kept-of (AnyList.R k m t P ks))) (leader-right true P js))
      (settled-right r (search m [] T) (refined r q) _
        (trans (refined-list r q) (trans (cong fst late) list-at))
        (refined-right r (search m [] T) q (subst (λ v → Right-verdict v (search m [] T)) (sym (cong snd late)) verdict-at) (λ h w u → cut-at h w (trans (sym (cong snd late)) u)))
        (trans (A.settled-once the-sum's) (trans (A.outcome-is the-sum's) (cong (search m []) E))))))
    where q = told-late m (just js) (kept-of A.R)

------------------------------------------------------------------------
-- 3. Any route with its tree

module _ (k m : Nat) where

  private
    plainly : (o : Outcome (Nat × Nat)) → refined plain (from-outcome o) ≡ from-outcome o
    plainly (outcome xs s) = refl

    of-plain : (T : Tree (Nat × Nat)) → explained k m plain T ≡ (answers (search m [] T) , it-is (status (search m [] T)))
    of-plain T = trans (plainly (search m [] T)) (by (search m [] T))
      where
      by : (o : Outcome (Nat × Nat)) → from-outcome o ≡ (answers o , it-is (status o))
      by (outcome xs s) = refl

  explained-list : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → fst (explained k m r T) ≡ answers (search m [] T)
  explained-list plain           T _    = cong fst (of-plain T)
  explained-list (hints-for t P) _ refl = trans (refined-list (hints-for t P) (quick-from k m by-index both-indexes the-sum's (hints-for t P) (guard-at t P))) (trans (cong fst (its-reply k m t P)) (list-at k m t P))

  explained-right : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Right-verdict (snd (explained k m r T)) (search m [] T)
  explained-right plain           T _    = subst (λ q → Right-verdict (snd q) (search m [] T)) (sym (of-plain T)) refl
  explained-right (hints-for t P) _ refl = refined-right (hints-for t P) o (quick-from k m by-index both-indexes the-sum's (hints-for t P) (guard-at t P))
    (subst (λ q → Right-verdict (snd q) o) (sym (its-reply k m t P)) (verdict-at k m t P)) (λ h w u → cut-at k m t P h w (trans (sym (cong snd (its-reply k m t P))) u))
    where o = search m [] (guard-at t P)

  -- A good path: the status is always known.
  explained-known : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Along-route all-on r → snd (explained k m r T) ≡ it-is (status (search m [] T))
  explained-known r T f p = refined-known r (search m [] T) (quick-from k m by-index both-indexes the-sum's r T) p (explained-right r T f)

  whole-right : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → whole k m r T ≡ search m [] T
  whole-right plain           T _    = refl
  whole-right (hints-for t P) _ refl = whole-at k m t P

------------------------------------------------------------------------
-- 4. After some decisions

fits-taken : (δ : Decisions) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Fits (taken δ r) (taken-tree δ T)
fits-taken []        r               T f    = f
fits-taken δ@(_ ∷ _) plain           T _    = tt
fits-taken δ@(_ ∷ _) (hints-for t P) _ refl = sym (after-guard δ t P)

search-taken : (m : Nat) (δ : Decisions) (T : Tree (Nat × Nat)) → search m [] (taken-tree δ T) ≡ search m δ T
search-taken m []        T = refl
search-taken m δ@(_ ∷ _) T = sym (same-search δ m T)

-- One decision more may be taken alone, if its key was open. So a session doesn't have to begin again.
module _ (i : ID) (b : Bool) (δ : Decisions) (open-key : decided i δ ≡ nothing) where

  one-more : {A : Set} (T : Tree A) → tree-after ((i , b) ∷ []) (tree-after δ T) ≡ tree-after ((i , b) ∷ δ) T
  one-more (ret v)        = refl
  one-more fail           = refl
  one-more (choice j l r) = trans (by (decided j δ) refl) (cong (λ c → pick c L R (choice j L R)) (sym (decided-newest i b δ j)))
    where
    once-more = tree-after ((i , b) ∷ [])
    l′ = tree-after δ l
    r′ = tree-after δ r
    L  = tree-after ((i , b) ∷ δ) l
    R  = tree-after ((i , b) ∷ δ) r
    decided-now : {c : Bool} → sameID j i ≡ true → decided j δ ≡ just c → ⊥
    decided-now s o = no-just (trans (sym open-key) (trans (cong (λ i → decided i δ) (sym (same-key j i s))) o))
      where
      no-just : {c : Bool} → _≡_ {A = Maybe Bool} nothing (just c) → ⊥
      no-just ()
    older : (c : Bool) → decided j δ ≡ just c → (s : Bool) → sameID j i ≡ s → once-more (pick (just c) l′ r′ (choice j l′ r′)) ≡ pick (newest s b (just c)) L R (choice j L R)
    older c     o true  s = ⊥-elim (decided-now s o)
    older false o false s = one-more l
    older true  o false s = one-more r
    by : (c : Maybe Bool) → decided j δ ≡ c → once-more (pick c l′ r′ (choice j l′ r′)) ≡ pick (newest (sameID j i) b c) L R (choice j L R)
    by (just c) o = older c o (sameID j i) refl
    by nothing  o = trans (cong (λ c → pick c (once-more l′) (once-more r′) (choice j (once-more l′) (once-more r′))) (decided-newest i b [] j))
      (both-sides (one-more l) (one-more r))
      where
      both-sides : once-more l′ ≡ L → once-more r′ ≡ R → pick (newest (sameID j i) b nothing) (once-more l′) (once-more r′) (choice j (once-more l′) (once-more r′)) ≡ pick (newest (sameID j i) b nothing) L R (choice j L R)
      both-sides p q = trans (cong (λ x → pick (newest (sameID j i) b nothing) x (once-more r′) (choice j x (once-more r′))) p) (cong (λ x → pick (newest (sameID j i) b nothing) L x (choice j L x)) q)

  -- So the reply for the query that was taken so far, with this decision taken, is the reference's.
  step-right : (k m : Nat) (r : Route) (T : Tree (Nat × Nat)) → Fits r T
             → whole k m (taken ((i , b) ∷ []) (taken δ r)) (taken-tree ((i , b) ∷ []) (taken-tree δ T)) ≡ search m ((i , b) ∷ δ) T
  step-right k m r T f = trans (whole-right k m _ _ (fits-taken ((i , b) ∷ []) _ _ (fits-taken δ r T f))) (trans (cong (search m []) (same-tree δ refl)) (search-taken m ((i , b) ∷ δ) T))
    where
    same-tree : (δ′ : Decisions) → δ′ ≡ δ → tree-after ((i , b) ∷ []) (taken-tree δ′ T) ≡ tree-after ((i , b) ∷ δ) T
    same-tree []         refl = refl
    same-tree δ′@(_ ∷ _) refl = one-more T

------------------------------------------------------------------------
-- 5. Offers

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  private
    r = route o s γ
    T = tree o s γ
    F = fits o s γ

    forgotten : (w : Verdict) (q : Outcome (Nat × Nat)) → Right-verdict w q → Right (forget w) q
    forgotten (it-is _)   q h = h
    forgotten (unknown _) q h = tt

  -- The three theorems of CA19F.ClientRight
  answers-right : fst (ask-quick k m o s γ) ≡ answers (search m [] T)
  answers-right = explained-list k m r T F

  told-right : Right (snd (ask-quick k m o s γ)) (search m [] T)
  told-right = forgotten (snd (explained k m r T)) (search m [] T) (explained-right k m r T F)

  outcome-right : ask k m o s γ ≡ search m [] T
  outcome-right = whole-right k m r T F

  -- The same after any decisions. The reference is the ordinary search that takes them as they are.
  module _ (δ : Decisions) where

    private
      r′ = taken δ r
      T′ = taken-tree δ T
      F′ = fits-taken δ r T F
      same = search-taken m δ T

    answers-after : fst (ask-quick-after k m δ o s γ) ≡ answers (search m δ T)
    answers-after = trans (explained-list k m r′ T′ F′) (cong answers same)

    told-after : Right (snd (ask-quick-after k m δ o s γ)) (search m δ T)
    told-after = subst (Right (snd (ask-quick-after k m δ o s γ))) same (forgotten (snd (explained k m r′ T′)) (search m [] T′) (explained-right k m r′ T′ F′))

    outcome-after : ask-after k m δ o s γ ≡ search m δ T
    outcome-after = trans (whole-right k m r′ T′ F′) same

    -- A chain is never refused, whatever was decided. So one search tells everything.
    module _ (d : Drawn-all Δ γ) (c : Chain-offer o s γ) where

      chain-good : Along-route all-on r′
      chain-good = by o c
        where
        at-point : (δ : Decisions) (P : Point) → Drawn-all (Point.scope P) (Point.numbers P) → (t : Nat) → Along-route all-on (taken δ (hints-for t P))
        at-point []        P d t = goes-through [] P d λ _ _ _ ()
        at-point δ@(_ ∷ _) P d t = point-after δ P d
        not-known : (δ : Decisions) → Along-route all-on (taken δ plain)
        not-known []      = tt
        not-known (_ ∷ _) = tt
        known : (P : Program Δ) → Chain P s γ → (t : Maybe Nat) → Along-route all-on (taken δ (route-for t (at-test P s γ)))
        known P c nothing  = not-known δ
        known P c (just t) = at-point δ (at-test P s γ) (drawn-at-test P s γ d c) t
        by : (o : Offer e f) → Chain-offer o s γ → Along-route all-on (taken δ (route o s γ))
        by (checked p)  c = known (Package.program p) c (numeral? (valueᴸ (Package.owed p) γ))
        by (ordinary _) c = not-known δ

      chain-known : snd (ask-quick-after k m δ o s γ) ≡ told-is (status (search m δ T))
      chain-known = trans (cong forget (explained-known k m r′ T′ F′ chain-good)) (cong (λ q → told-is (status q)) same)

  -- Beside the two installed clients: no status that one of them tells is lost.
  keeps-improved : (w : Status) → snd (Improved.ask-quick k m o s γ) ≡ told-is w → snd (ask-quick k m o s γ) ≡ told-is w
  keeps-improved w = by (quick-from k m by-index both-indexes the-sum's r T)
    where
    by : (q : List (Nat × Nat) × Verdict) → forget (snd q) ≡ told-is w → forget (snd (refined r q)) ≡ told-is w
    by (xs , it-is _)   h = h
    by (xs , unknown _) ()

  keeps-client : (w : Status) → snd (Client.ask-quick k m o s γ) ≡ told-is w → snd (ask-quick k m o s γ) ≡ told-is w
  keeps-client w h = keeps-improved w (ImprovedRight.nothing-lost k m o s γ w h)
