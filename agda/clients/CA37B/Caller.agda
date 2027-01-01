{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: CA36Q's caller, and behind it the guards that a request doesn't write. What CA36Q supports
-- gets its reply. "Unsupported" now promises that names and any one guard can't say the request.
module CA37B.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run; sound)
open import CA15E.Assignments using (Assignment)
open import CA34A.Asked using (names-at)
open import CA35B.Language
open import CA35B.Rows using (_⊑_; Of; part; all; wanted)
open import CA35B.Run using (Ended; run; run-right)
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported; say; reply; as-planned)
import CA36A.Caller as Ordinary
open import CA36A.Select using (Selected; Works; select)
open import CA36A.Wider
open import CA36B.Guard using (Help; ask-guard)
open import CA36B.GuardRight using (guard-right)
import CA36Q.Caller as Landed
open import CA37B.Choose
open import CA37B.Rows

module _ (h : Help) (k : Nat) (p : Assignment) (s : Supply) where

  -- A route is about the request and x's bound. It can be used for many targets.
  carry : {r : Request} {b : Nat} → Route r b → (t c fuel : Nat) → Reply
  carry         (selected q) t c fuel = Landed.carry h k p s (inl q) t c fuel
  carry {b = b} (beside g)   t c fuel = say (ask-guard h k fuel s b t c (u g) (v g) (names-at s b c (list (others g))))
  carry         (beyond _)   t c fuel = unsupported

  ask : (r : Request) (b t c fuel : Nat) → Reply
  ask r b t c fuel = carry (choose r b) t c fuel

  ----------------------------------------------------------------------
  -- 1. What CA36Q supports gets its reply, at every fuel.

  as-before : (r : Request) (b t c fuel : Nat) → (Landed.ask h k p s r b t c fuel ≡ unsupported → ⊥) → ask r b t c fuel ≡ Landed.ask h k p s r b t c fuel
  as-before r b t c fuel n = by (select r b) n
    where
    by : (q : Selected r b) → (Landed.carry h k p s q t c fuel ≡ unsupported → ⊥) → carry (widen q) t c fuel ≡ Landed.carry h k p s q t c fuel
    by (inl _) n = refl
    by (inr _) n = ⊥-elim (n refl)

  ----------------------------------------------------------------------
  -- 2. Every reply is that of the route's ordinary search, with rows, order, repetitions and status.

  ordinary : {r : Request} {b : Nat} → Route r b → (t c fuel : Nat) → Reply
  ordinary         (selected q) t c fuel = Ordinary.carry k p s (inl q) t c fuel
  ordinary {b = b} (beside g)   t c fuel = say (beside-search s b t c fuel g)
  ordinary         (beyond _)   t c fuel = unsupported

  same-carry : {r : Request} {b : Nat} (q : Route r b) (t c fuel : Nat) → carry q t c fuel ≡ ordinary q t c fuel
  same-carry         (selected q) t c fuel = Landed.same-carry h k p s (inl q) t c fuel
  same-carry {b = b} (beside g)   t c fuel = cong say (guard-right h k fuel s b t c (u g) (v g) (names-at s b c (list (others g))))
  same-carry         (beyond _)   t c fuel = refl

  same-reply : (r : Request) (b t c fuel : Nat) → ask r b t c fuel ≡ ordinary (choose r b) t c fuel
  same-reply r b t c fuel = same-carry (choose r b) t c fuel

  ----------------------------------------------------------------------
  -- 3. The promises, at every fuel

  Promise : (r : Request) (b t c : Nat) → Reply → Set
  Promise r b t c (complete rows)   = rows ≡ wanted (meant r) b t c
  Promise r b t c (incomplete rows) = rows ⊑ wanted (meant r) b t c
  Promise r b t c unsupported       = Beyond (meant r) b

  private
    said : (r : Request) (b t c : Nat) (o : Outcome (Nat × Nat)) → Of (wanted (meant r) b t c) o → Promise r b t c (say o)
    said r b t c (outcome rows exhausted) h = all h tt
    said r b t c (outcome rows cut)       h = part h

    -- For what is selected, the promises are CA36A's.
    of-selected : (r : Request) (b t c fuel : Nat) (q : Σ (Plan r b) Works) → Promise r b t c (Ordinary.carry k p s (inl q) t c fuel)
    of-selected r b t c fuel (q , w) = subst (λ o → Promise r b t c (reply o)) (sym (as-planned k p s q t c fuel)) (planned q w)
      where
      open import CA36A.Select using (names-work; guard-works)
      planned : (q : Plan r b) → Works q → Promise r b t c (reply (run s q t c fuel))
      planned q (names-work n)              = said r b t c _ (run-right s q t c fuel)
      planned q (guard-works u v l n e un) = said r b t c _ (run-right s q t c fuel)

  kept : (r : Request) (b t c fuel : Nat) → Promise r b t c (ask r b t c fuel)
  kept r b t c fuel = subst (Promise r b t c) (sym (same-reply r b t c fuel)) (by (choose r b))
    where
    by : (q : Route r b) → Promise r b t c (ordinary q t c fuel)
    by (selected q) = of-selected r b t c fuel q
    by (beside g)   = said r b t c _ (beside-right s b t c fuel (meant r) g)
    by (beyond n)   = n

  ----------------------------------------------------------------------
  -- 4. With enough fuel no reply is incomplete.

  Settled : Reply → Set
  Settled (complete _)   = ⊤
  Settled (incomplete _) = ⊥
  Settled unsupported    = ⊤

  private
    settles : (o : Outcome (Nat × Nat)) → Exhausted (status o) → Settled (say o)
    settles (outcome _ exhausted) _ = tt
    settles (outcome _ cut)       ()

    settles-maybe : (o : Maybe (Outcome (Nat × Nat))) → Ended o → Settled (reply o)
    settles-maybe (just o) e = settles o e
    settles-maybe nothing  _ = tt

  settled : (r : Request) (b t c fuel : Nat) → Enough s b t c fuel → Settled (ask r b t c fuel)
  settled r b t c fuel e = subst Settled (sym (same-reply r b t c fuel)) (by (choose r b))
    where
    by : (q : Route r b) → Settled (ordinary q t c fuel)
    by (selected (q , w)) = subst (λ o → Settled (reply o)) (sym (as-planned k p s q t c fuel)) (settles-maybe (run s q t c fuel) (selected-ends s b t c fuel q w e))
    by (beside g)         = settles _ (beside-ends s b t c fuel g e)
    by (beyond _)         = tt

------------------------------------------------------------------------
-- 5. Two requests that mean the same for the pairs that the search meets, however they are written. With
-- enough fuel they get one reply. With little fuel nothing is promised: their guards can differ.

module _ (h : Help) (k : Nat) (p : Assignment) (s : Supply) (r r′ : Request) (b t c : Nat) (e : Alike b (meant r) (meant r′)) where

  private
    alike-replies : (q q′ : Reply) → Promise h k p s r b t c q → Promise h k p s r′ b t c q′ → Settled h k p s q → Settled h k p s q′
         → (q ≡ unsupported → q′ ≡ unsupported) → (q′ ≡ unsupported → q ≡ unsupported) → q ≡ q′
    alike-replies (complete xs) (complete ys) a a′ _ _ _ _ = cong complete (trans a (trans (wanted-alike (meant r) (meant r′) b t c e) (sym a′)))
    alike-replies unsupported   unsupported   _ _  _ _ _ _ = refl
    alike-replies (complete _)  unsupported   _ _  _ _ _ n = n refl
    alike-replies unsupported   (complete _)  _ _  _ _ n _ = sym (n refl)
    alike-replies (incomplete _) _              _ _ () _ _ _
    alike-replies (complete _)   (incomplete _) _ _ _ () _ _
    alike-replies unsupported    (incomplete _) _ _ _ () _ _

    never : {A : Set} (o : Outcome (Nat × Nat)) → say o ≡ unsupported → A
    never (outcome _ exhausted) ()
    never (outcome _ cut)       ()

    -- Support depends on the meaning only.
    goes-over : (h h′ : Help) (k k′ : Nat) (p p′ : Assignment) (s s′ : Supply) (r r′ : Request) (fuel fuel′ : Nat) → Alike b (meant r) (meant r′)
              → ask h k p s r b t c fuel ≡ unsupported → ask h′ k′ p′ s′ r′ b t c fuel′ ≡ unsupported
    goes-over h h′ k k′ p p′ s s′ r r′ fuel fuel′ e n = by (choose r′ b) (beyond-alike b (meant r) (meant r′) e (subst (Promise h k p s r b t c) n (kept h k p s r b t c fuel)))
      where
      by : (q : Route r′ b) → Beyond (meant r′) b → carry h′ k′ p′ s′ q t c fuel′ ≡ unsupported
      by (beyond _)               _ = refl
      by (beside g)               n = ⊥-elim (snd n (u g) (v g) (sound (meant r′) b g))
      by (selected (_ , w))       n = ⊥-elim (works w n)
        where
        open import CA36A.Select using (names-work; guard-works)
        works : {q : Plan r′ b} → Works q → Beyond (meant r′) b → ⊥
        works (names-work m)               (un , _)   = un _ _ (exact m)
        works (guard-works u v l m e _) (_ , none) = none u v (meant l , (_ , _ , exact m) , λ x y _ _ → e x y)

  same-answer : (fuel : Nat) → Enough s b t c fuel → ask h k p s r b t c fuel ≡ ask h k p s r′ b t c fuel
  same-answer fuel e′ = alike-replies _ _ (kept h k p s r b t c fuel) (kept h k p s r′ b t c fuel) (settled h k p s r b t c fuel e′) (settled h k p s r′ b t c fuel e′)
    (goes-over h h k k p p s s r r′ fuel fuel e) (goes-over h h k k p p s s r′ r fuel fuel λ x y x≤ y≤ → sym (e x y x≤ y≤))
