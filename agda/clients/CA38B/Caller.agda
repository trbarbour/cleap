{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: CA37Q's caller, and behind it two guards. What CA37Q supports gets its reply. "Unsupported" now promises that names with any one or two
-- guards can't say the request. The strategy is given, as in CA37Q. For two guards there is one solver, the one for the target.
module CA38B.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run; sound)
open import CA15E.Assignments using (Assignment)
open import CA34A.Asked using (names-at)
open import CA35B.Language
open import CA35B.Rows using (_⊑_; Of; part; all; wanted)
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported; say)
open import CA36A.Select using (names-work; guard-works)
open import CA36A.Wider using (Single; single-guard; sound)
open import CA36B.Guard using (when-decided)
open import CA37A.Select using (Route; names; guard; no-route)
open import CA37B.Choose using (Beyond; Alike; selected; beside; beyond; choose) renaming (Route to Proved)
import CA37B.Caller as One
open import CA37B.Rows using (Enough; wanted-alike)
open import CA37Q.Caller using (Strategy; ordinary; solving)
import CA37Q.Caller as Landed
open import CA37Q.Same using (as-route; wide-is)
open import CA37Q.Wide using (wide)
open import CA38B.Choose hiding (after)
open import CA38B.Fast
open import CA38B.Rows
open import CA38B.Solver using (ask-two)
open import CA38B.SolverRight using (ask-two-right)
open import CA38B.Two using (two-at)

------------------------------------------------------------------------
-- 1. What runs

module _ (k : Nat) (p : Assignment) (s : Supply) where

  with-two-guards : Strategy → Maybe Two → (b t c fuel : Nat) → Reply
  with-two-guards ordinary    (just (two u v u′ v′ l)) b t c fuel = say (search fuel (names-at s b c l) (two-at s b t c u v u′ v′))
  with-two-guards (solving _) (just (two u v u′ v′ l)) b t c fuel = say (ask-two k fuel s b t c u v u′ v′ (names-at s b c l))
  with-two-guards _           nothing                  b t c fuel = unsupported

  carry : Strategy → Route → Request → (b t c fuel : Nat) → Reply
  carry σ no-route      r b t c fuel = with-two-guards σ (quick-two (meant r) b) b t c fuel
  carry σ (names l)     r b t c fuel = Landed.carry k p s σ (names l) b t c fuel
  carry σ (guard u v l) r b t c fuel = Landed.carry k p s σ (guard u v l) b t c fuel

  ask-by : Strategy → (r : Request) (b t c fuel : Nat) → Reply
  ask-by σ r b = carry σ (wide r b) r b

------------------------------------------------------------------------
-- 2. What CA37Q supports has its reply, at every fuel.

as-before : (k : Nat) (p : Assignment) (s : Supply) (σ : Strategy) (r : Request) (b t c fuel : Nat) → (Landed.ask-by k p s σ r b t c fuel ≡ unsupported → ⊥)
          → ask-by k p s σ r b t c fuel ≡ Landed.ask-by k p s σ r b t c fuel
as-before k p s σ r b t c fuel = by σ (wide r b)
  where
  by : (σ : Strategy) (q : Route) → (Landed.carry k p s σ q b t c fuel ≡ unsupported → ⊥) → carry k p s σ q r b t c fuel ≡ Landed.carry k p s σ q b t c fuel
  by σ           (names _)     n = refl
  by σ           (guard _ _ _) n = refl
  by ordinary    no-route      n = ⊥-elim (n refl)
  by (solving _) no-route      n = ⊥-elim (n refl)

------------------------------------------------------------------------
-- 3. Every reply is that of the route's ordinary search.

-- A route with its proofs
data Proved-two (r : Request) (b : Nat) : Set where
  earlier : (q : Proved r b) → (as-route q ≡ no-route → ⊥) → Proved-two r b
  double  : Beyond (meant r) b → Double (meant r) b → Proved-two r b
  too-far : Beyond-two (meant r) b → Proved-two r b

after-one : {r : Request} {b : Nat} → Beyond (meant r) b → Double (meant r) b ⊎ None (meant r) b → Proved-two r b
after-one         n (inl g) = double n g
after-one {r} {b} n (inr k) = too-far (n , no-two (meant r) b n k)

widen-two : {r : Request} {b : Nat} → Proved r b → Proved-two r b
widen-two         (selected (q , names-work n))              = earlier (selected (q , names-work n)) λ ()
widen-two         (selected (q , guard-works u v l n e un)) = earlier (selected (q , guard-works u v l n e un)) λ ()
widen-two         (beside (single-guard u v i un n))         = earlier (beside (single-guard u v i un n)) λ ()
widen-two {r} {b} (beyond n)                                 = after-one n (find-two (meant r) b)

choose-two : (r : Request) (b : Nat) → Proved-two r b
choose-two r b = widen-two (choose r b)

module _ (k : Nat) (p : Assignment) (s : Supply) where

  -- The ordinary search of a route
  plain : {r : Request} {b : Nat} → Proved-two r b → (t c fuel : Nat) → Reply
  plain         (earlier q _) t c fuel = One.ordinary when-decided k p s q t c fuel
  plain {b = b} (double _ g)  t c fuel = say (two-search s b t c fuel g)
  plain         (too-far _)   t c fuel = unsupported

  private
    module _ (σ : Strategy) (r : Request) (b t c fuel : Nat) where

      one-guard : (q : Proved r b) → Landed.carry k p s σ (as-route q) b t c fuel ≡ One.ordinary when-decided k p s q t c fuel
      one-guard q = trans (Landed.same-carry when-decided k p s σ q t c fuel) (One.same-carry when-decided k p s q t c fuel)

      two-way : (σ : Strategy) (g : Double (meant r) b) → with-two-guards k p s σ (just (as-two g)) b t c fuel ≡ say (two-search s b t c fuel g)
      two-way ordinary    g = refl
      two-way (solving _) g = cong say (ask-two-right k fuel s b t c (u g) (v g) (u′ g) (v′ g) (names-at s b c (list (others g))))

      refused-two : (σ : Strategy) → with-two-guards k p s σ nothing b t c fuel ≡ unsupported
      refused-two ordinary    = refl
      refused-two (solving _) = refl

      behind : (n : Beyond (meant r) b) (f : Double (meant r) b ⊎ None (meant r) b) → with-two-guards k p s σ (found-two f) b t c fuel ≡ plain (after-one {r} n f) t c fuel
      behind n (inl g) = two-way σ g
      behind n (inr _) = refused-two σ

      same-carry : (q : Proved r b) → carry k p s σ (as-route q) r b t c fuel ≡ plain (widen-two q) t c fuel
      same-carry (selected (q , names-work n))              = one-guard (selected (q , names-work n))
      same-carry (selected (q , guard-works u v l n e un)) = one-guard (selected (q , guard-works u v l n e un))
      same-carry (beside (single-guard u v i un n))         = one-guard (beside (single-guard u v i un n))
      same-carry (beyond n) = trans (cong (λ m → with-two-guards k p s σ m b t c fuel) (quick-two-is (meant r) b)) (behind n (find-two (meant r) b))

  same-reply : (σ : Strategy) (r : Request) (b t c fuel : Nat) → ask-by k p s σ r b t c fuel ≡ plain (choose-two r b) t c fuel
  same-reply σ r b t c fuel = trans (cong (λ q → carry k p s σ q r b t c fuel) (wide-is r b)) (same-carry σ r b t c fuel (choose r b))

  -- So no strategy changes a reply.
  no-difference : (σ τ : Strategy) (r : Request) (b t c fuel : Nat) → ask-by k p s σ r b t c fuel ≡ ask-by k p s τ r b t c fuel
  no-difference σ τ r b t c fuel = trans (same-reply σ r b t c fuel) (sym (same-reply τ r b t c fuel))

  ----------------------------------------------------------------------
  -- 4. The promises, at every fuel

  Promise : (r : Request) (b t c : Nat) → Reply → Set
  Promise r b t c (complete rows)   = rows ≡ wanted (meant r) b t c
  Promise r b t c (incomplete rows) = rows ⊑ wanted (meant r) b t c
  Promise r b t c unsupported       = Beyond-two (meant r) b

  private
    said : (r : Request) (b t c : Nat) (o : Outcome (Nat × Nat)) → Of (wanted (meant r) b t c) o → Promise r b t c (say o)
    said r b t c (outcome rows exhausted) h = all h tt
    said r b t c (outcome rows cut)       h = part h

    never : {A : Set} (o : Outcome (Nat × Nat)) → say o ≡ unsupported → A
    never (outcome _ exhausted) ()
    never (outcome _ cut)       ()

    -- A route that is found isn't refused, whatever its search says.
    supported : (r : Request) (b t c fuel : Nat) (q : Proved r b) → (as-route q ≡ no-route → ⊥) → One.ordinary when-decided k p s q t c fuel ≡ unsupported → ⊥
    supported r b t c fuel q f e = by q f (trans (Landed.same-carry when-decided k p s ordinary q t c fuel) (trans (One.same-carry when-decided k p s q t c fuel) e))
      where
      by : (q : Proved r b) → (as-route q ≡ no-route → ⊥) → Landed.carry k p s ordinary (as-route q) b t c fuel ≡ unsupported → ⊥
      by (selected (q , names-work n))              f e = never _ e
      by (selected (q , guard-works u v l n d un)) f e = never _ e
      by (beside (single-guard u v i un n))         f e = never _ e
      by (beyond _)                                 f e = f refl

    from-one : (r : Request) (b t c : Nat) (q : Reply) → (q ≡ unsupported → ⊥) → One.Promise when-decided k p s r b t c q → Promise r b t c q
    from-one r b t c (complete _)   n h = h
    from-one r b t c (incomplete _) n h = h
    from-one r b t c unsupported    n h = ⊥-elim (n refl)

  kept : (σ : Strategy) (r : Request) (b t c fuel : Nat) → Promise r b t c (ask-by k p s σ r b t c fuel)
  kept σ r b t c fuel = subst (Promise r b t c) (sym (trans (cong (λ q → carry k p s σ q r b t c fuel) (wide-is r b)) (same-carry σ r b t c fuel (choose r b)))) (by (choose r b) refl)
    where
    one : (q : Proved r b) → choose r b ≡ q → One.Promise when-decided k p s r b t c (One.ordinary when-decided k p s q t c fuel)
    one q e = subst (One.Promise when-decided k p s r b t c) (trans (One.same-reply when-decided k p s r b t c fuel) (cong (λ q → One.ordinary when-decided k p s q t c fuel) e)) (One.kept when-decided k p s r b t c fuel)
    after : (n : Beyond (meant r) b) (f : Double (meant r) b ⊎ None (meant r) b) → Promise r b t c (plain (after-one {r} n f) t c fuel)
    after n (inl g) = said r b t c _ (two-right s b t c fuel (meant r) g)
    after n (inr k) = n , no-two (meant r) b n k
    by : (q : Proved r b) → choose r b ≡ q → Promise r b t c (plain (widen-two q) t c fuel)
    by q@(selected (_ , names-work _))             e = from-one r b t c _ (supported r b t c fuel q λ ()) (one q e)
    by q@(selected (_ , guard-works _ _ _ _ _ _)) e = from-one r b t c _ (supported r b t c fuel q λ ()) (one q e)
    by q@(beside (single-guard _ _ _ _ _))         e = from-one r b t c _ (supported r b t c fuel q λ ()) (one q e)
    by (beyond n)                                  e = after n (find-two (meant r) b)

  ----------------------------------------------------------------------
  -- 5. With enough fuel no reply is incomplete.

  Settled : Reply → Set
  Settled = One.Settled when-decided k p s

  settled : (σ : Strategy) (r : Request) (b t c fuel : Nat) → Enough s b t c fuel → Settled (ask-by k p s σ r b t c fuel)
  settled σ r b t c fuel e = subst Settled (sym (trans (cong (λ q → carry k p s σ q r b t c fuel) (wide-is r b)) (same-carry σ r b t c fuel (choose r b)))) (by (choose r b) refl)
    where
    ends : (o : Outcome (Nat × Nat)) → Exhausted (status o) → Settled (say o)
    ends (outcome _ exhausted) _ = tt
    ends (outcome _ cut)       ()
    one : (q : Proved r b) → choose r b ≡ q → Settled (One.ordinary when-decided k p s q t c fuel)
    one q d = subst Settled (trans (One.same-reply when-decided k p s r b t c fuel) (cong (λ q → One.ordinary when-decided k p s q t c fuel) d)) (One.settled when-decided k p s r b t c fuel e)
    after : (n : Beyond (meant r) b) (f : Double (meant r) b ⊎ None (meant r) b) → Settled (plain (after-one {r} n f) t c fuel)
    after n (inl g) = ends _ (two-ends s b t c fuel g e)
    after n (inr k) = tt
    by : (q : Proved r b) → choose r b ≡ q → Settled (plain (widen-two q) t c fuel)
    by q@(selected (_ , names-work _))             d = one q d
    by q@(selected (_ , guard-works _ _ _ _ _ _)) d = one q d
    by q@(beside (single-guard _ _ _ _ _))         d = one q d
    by (beyond n)                                  d = after n (find-two (meant r) b)

------------------------------------------------------------------------
-- 6. Two requests that mean the same for the pairs that the search meets get one reply with enough fuel, however they are written.
-- With little fuel nothing is promised: their guards can differ.

module _ (k : Nat) (p : Assignment) (s : Supply) (σ : Strategy) (r r′ : Request) (b t c : Nat) where

  private
    never : {A : Set} (o : Outcome (Nat × Nat)) → say o ≡ unsupported → A
    never (outcome _ exhausted) ()
    never (outcome _ cut)       ()

    -- What is beyond two guards is refused, whatever the route.
    refused : (r : Request) (fuel : Nat) → Beyond-two (meant r) b → ask-by k p s σ r b t c fuel ≡ unsupported
    refused r fuel (n , none) = trans (same-reply k p s σ r b t c fuel) (by (choose-two r b))
      where
      one : Proved r b → (q : Proved r b) → (as-route q ≡ no-route → ⊥) → ⊥
      one _ (selected (_ , names-work m))               f = fst n _ _ (exact m)
      one _ (selected (_ , guard-works u v l m e _)) f = snd n u v (meant l , (_ , _ , exact m) , λ x y _ _ → e x y)
      one _ (beside g)                                  f = snd n (Single.u g) (Single.v g) (sound (meant r) b g)
      one _ (beyond _)                                  f = f refl
      by : (q : Proved-two r b) → plain k p s q t c fuel ≡ unsupported
      by (earlier q f) = ⊥-elim (one q q f)
      by (double _ g)  = ⊥-elim (none (u g) (v g) (u′ g) (v′ g) (both-guard (meant r) b g))
      by (too-far _)   = refl

  same-answer : Alike b (meant r) (meant r′) → (fuel : Nat) → Enough s b t c fuel → ask-by k p s σ r b t c fuel ≡ ask-by k p s σ r′ b t c fuel
  same-answer e fuel enough = by _ _ refl refl (kept k p s σ r b t c fuel) (kept k p s σ r′ b t c fuel) (settled k p s σ r b t c fuel enough) (settled k p s σ r′ b t c fuel enough)
    where
    by : (q q′ : Reply) → ask-by k p s σ r b t c fuel ≡ q → ask-by k p s σ r′ b t c fuel ≡ q′ → Promise k p s r b t c q → Promise k p s r′ b t c q′ → Settled k p s q → Settled k p s q′ → q ≡ q′
    by (complete xs) (complete ys) _ _ a a′ _ _ = cong complete (trans a (trans (wanted-alike (meant r) (meant r′) b t c e) (sym a′)))
    by unsupported   q′            _ d a _  _ _ = trans (sym (refused r′ fuel (beyond-two-alike b (meant r) (meant r′) e a))) d
    by q             unsupported   d _ _ a  _ _ = trans (sym d) (refused r fuel (beyond-two-alike b (meant r′) (meant r) (λ x y x≤ y≤ → sym (e x y x≤ y≤)) a))
    by (incomplete _) _              _ _ _ _ () _
    by (complete _)   (incomplete _) _ _ _ _ _ ()
