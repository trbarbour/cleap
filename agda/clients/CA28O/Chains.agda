{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, the certificates of chains. A chain of independent `upTo` draws has one for
-- each budget and fuel, and after any decisions once these are taken. Before they are taken
-- a decision for a value may block the way (`Controls`). What was a certificate before is
-- one afterwards. The theorems about the clients are in `ChainsRight`.
module CA28O.Chains where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA15E.Sound using (Each)
open import CA18B.Hints
open import CA18B.Justified using (Known-key)
open import CA19F.Package using (Offer; Package; checked; ordinary; route; route-for)
open import CA19F.Queries using (change-offer; wider-offer)
open import CA19F.Program
open import CA27B.Chains
open import CA27B.Numbers
open import CA27B.Path using (Open; Shut)
open import CA27B.Right using (Through; Through-route)
open import CA28O.Preset
open import CA28O.Use
open import CA28O.Way

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. `upTo` after any decisions

module _ (δ : Decisions) where

  numeral-after : (n : Nat) → resolve δ (numᴸ n) ≡ numᴸ n
  numeral-after zero    = refl
  numeral-after (suc n) = cong sucᴸ (numeral-after n)

  private
    straight-numeral : (n : Nat) → Along [] all-on (resolve δ (numᴸ n))
    straight-numeral n = subst (Along [] all-on) (sym (numeral-after n)) (numeral-along [] all-on n)

  -- Whatever was decided, the way that goes on asks for all keys that are left.
  upTo-after : (n : Nat) (s : Supply) → Along [] all-on (resolve δ (upToᴸ s (numᴸ n)))
  upTo-after zero    s = tt
  upTo-after (suc n) s = by (decided s δ)
    where
    here′ = resolve δ (numᴸ (suc n))
    rest = resolve δ (upToᴸ (left (right s)) (numᴸ n))
    by : (c : Maybe Bool) → Along [] all-on (pick c here′ rest (choiceᴺ s here′ rest))
    by (just false) = straight-numeral (suc n)
    by (just true)  = upTo-after n (left (right s))
    by nothing      = upTo-after n (left (right s)) , λ i k → ⊥-elim (numeral-keyless (suc n) i (subst (λ a → Known-key (keysᴺ a) i) (numeral-after (suc n)) k))

  private
    drawn-after : (a : Natᴸ) → Drawn-number a → Along [] all-on (resolve δ a)
    drawn-after _ (a-numeral n refl) = straight-numeral n
    drawn-after _ (an-upTo s n refl) = upTo-after n s

    value-drawn : (γ : Envᴸ Γ) → Drawn-all Γ γ → (x : Var Γ nat) → Drawn-number (valueᴸ x γ)
    value-drawn γ       (_ , d) here                  = d
    value-drawn (γ , _) (d , _) (there {σ = nat} x)   = value-drawn γ d x
    value-drawn (γ , _) d       (there {σ = _ ⊗ _} x) = value-drawn γ d x

    on-items : (e : Assignment) (γ : Envᴸ Γ) → ((x : Var Γ nat) → Along [] e (resolve δ (valueᴸ x γ))) → (us : List (Item Γ)) → Each (Along-item [] e (resolve-all δ Γ γ)) us
    on-items e γ h []          = tt
    on-items e γ h (unit ∷ us) = tt , on-items e γ h us
    on-items e γ h (at x ∷ us) = subst (Along [] e) (sym (value-after δ γ x)) (h x) , on-items e γ h us

  point-after : (P : Point) → Drawn-all (Point.scope P) (Point.numbers P) → Through [] all-on (resolve-point δ P)
  point-after P d = on-items all-on (Point.numbers P) (λ x → drawn-after _ (value-drawn (Point.numbers P) d x)) (items (Point.sum P))

  ----------------------------------------------------------------------
  -- 2. Taking the decisions loses no certificate, for any numbers.

  private
    first-part : (js : List ID) {ls : List ID} {i : ID} → Known-key js i → Known-key (js ++ ls) i
    first-part (_ ∷ js) (inl _ , p) = inl tt , p
    first-part (_ ∷ js) (inr x , p) = let y , q = first-part js (x , p) in inr y , q

    second-part : (js : List ID) {ls : List ID} {i : ID} → Known-key ls i → Known-key (js ++ ls) i
    second-part []       k = k
    second-part (_ ∷ js) k = let y , q = second-part js k in inr y , q

    in-either : (js : List ID) {ls : List ID} {i : ID} → Known-key (js ++ ls) i → Known-key js i ⊎ Known-key ls i
    in-either []       k           = inr k
    in-either (_ ∷ js) (inl _ , p) = inl (inl tt , p)
    in-either (_ ∷ js) {i = i} (inr x , p) = later (in-either js (x , p))
      where
      later : Known-key js i ⊎ _ → Known-key (_ ∷ js) i ⊎ _
      later (inl (x , p)) = inl (inr x , p)
      later (inr k)       = inr k

    -- The keys that are left are keys of the number, and open.
    left-over : (a : Natᴸ) (i : ID) → Known-key (keysᴺ (resolve δ a)) i → Known-key (keysᴺ a) i × Open δ i
    left-over zeroᴸ           i (() , _)
    left-over (sucᴸ a)        i k = left-over a i k
    left-over failᴺ           i (() , _)
    left-over (choiceᴺ j l r) i k = by (decided j δ) refl k
      where
      in-l : Known-key (keysᴺ (resolve δ l)) i → Known-key (keysᴺ (choiceᴺ j l r)) i × Open δ i
      in-l k = let (x , p) , o = left-over l i k ; y , q = first-part (keysᴺ l) (x , p) in (inr y , q) , o
      in-r : Known-key (keysᴺ (resolve δ r)) i → Known-key (keysᴺ (choiceᴺ j l r)) i × Open δ i
      in-r k = let q , o = left-over r i k ; y , p = second-part (keysᴺ l) q in (inr y , p) , o
      by : (c : Maybe Bool) → decided j δ ≡ c → Known-key (keysᴺ (pick c (resolve δ l) (resolve δ r) (choiceᴺ j (resolve δ l) (resolve δ r)))) i → Known-key (keysᴺ (choiceᴺ j l r)) i × Open δ i
      by (just false) o k           = in-l k
      by (just true)  o k           = in-r k
      by nothing      o (inl _ , p) = (inl tt , p) , subst (Open δ) p o
      by nothing      o (inr x , p) = on (in-either (keysᴺ (resolve δ l)) (x , p))
        where
        on : _ ⊎ _ → _
        on (inl k) = in-l k
        on (inr k) = in-r k

    along-after : (e : Assignment) → Agrees δ e → (a : Natᴸ) → Along δ e a → Along [] e (resolve δ a)
    along-after e g zeroᴸ           h = tt
    along-after e g (sucᴸ a)        h = along-after e g a h
    along-after e g (choiceᴺ i l r) h = by (decided i δ) refl
      where
      none-left : (a : Natᴸ) → ((j : ID) → Known-key (keysᴺ a) j → Shut δ j) → (j : ID) → Known-key (keysᴺ (resolve δ a)) j → Shut [] j
      none-left a h j k _ = let q , o = left-over a j k in h j q o
      on-l : AlongC false δ e l r → Along [] e (resolve δ l)
      on-l (h , _) = along-after e g l h
      on-r : AlongC true δ e l r → Along [] e (resolve δ r)
      on-r (h , _) = along-after e g r h
      by : (c : Maybe Bool) → decided i δ ≡ c → Along [] e (pick c (resolve δ l) (resolve δ r) (choiceᴺ i (resolve δ l) (resolve δ r)))
      by (just false) o = on-l (subst (λ b → AlongC b δ e l r) (g i false o) h)
      by (just true)  o = on-r (subst (λ b → AlongC b δ e l r) (g i true o) h)
      by nothing      o = split (e i) h
        where
        split : (b : Bool) → AlongC b δ e l r → AlongC b [] e (resolve δ l) (resolve δ r)
        split false h = on-l h , none-left r (snd h)
        split true  h = on-r h , none-left l (snd h)

  before-is-enough : (e : Assignment) (P : Point) → Agrees δ e → Through δ e P → Through [] e (resolve-point δ P)
  before-is-enough e P g h = each (items (Point.sum P)) h
    where
    each : (us : List (Item (Point.scope P))) → Each (Along-item δ e (Point.numbers P)) us → Each (Along-item [] e (resolve-all δ (Point.scope P) (Point.numbers P))) us
    each []          _       = tt
    each (unit ∷ us) (_ , h) = tt , each us h
    each (at x ∷ us) (c , h) = subst (Along [] e) (sym (value-after δ (Point.numbers P) x)) (along-after e g (valueᴸ x (Point.numbers P)) c) , each us h

------------------------------------------------------------------------
-- 3. Offers whose program is a chain

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (d : Drawn-all Δ γ) (c : Chain-offer o s γ) where

  chain-after : (δ : Decisions) → Through-route (route-after δ (route o s γ))
  chain-after δ = by o c
    where
    known : (P : Program Δ) → Chain P s γ → (t : Maybe Nat) → Through-route (route-after δ (route-for t (at-test P s γ)))
    known P c nothing  = tt
    known P c (just t) = all-on , point-after δ (at-test P s γ) (drawn-at-test P s γ d c)
    by : (o : Offer e f) → Chain-offer o s γ → Through-route (route-after δ (route o s γ))
    by (checked p)  c = known (Package.program p) c (numeral? (valueᴸ (Package.owed p) γ))
    by (ordinary _) c = tt

  -- What a user of a chain runs
  ask-chain : (k m : Nat) → Outcome (Nat × Nat)
  ask-chain k m = ask-certified k m o s γ (offer-through o s γ d c)

  ask-chain-after : (k m : Nat) → Decisions → Outcome (Nat × Nat)
  ask-chain-after k m δ = ask-certified-after k m o s γ δ (chain-after δ)

------------------------------------------------------------------------
-- 4. Two generated queries, for all arguments

change-args : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
change-args t b c = ((tt , numᴸ t) , numᴸ b) , numᴸ c

change-drawn : (t b c : Nat) → Drawn-all (∅ ▸ nat ▸ nat ▸ nat) (change-args t b c)
change-drawn t b c = ((tt , a-numeral t refl) , a-numeral b refl) , a-numeral c refl

change-chain : (t b c : Nat) → Chain-offer change-offer [] (change-args t b c)
change-chain t b c = an-upTo _ b refl , an-upTo _ c refl , tt

wider-args : Nat → Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
wider-args t u b c = change-args t u b , numᴸ c

wider-drawn : (t u b c : Nat) → Drawn-all (∅ ▸ nat ▸ nat ▸ nat ▸ nat) (wider-args t u b c)
wider-drawn t u b c = change-drawn t u b , a-numeral c refl

wider-chain : (t u b c : Nat) → Chain-offer wider-offer [] (wider-args t u b c)
wider-chain t u b c = an-upTo _ b refl , an-upTo _ u refl , an-upTo _ c refl , tt

module _ (k m : Nat) (δ : Decisions) where

  ask-change : Nat → Nat → Nat → Outcome (Nat × Nat)
  ask-change t b c = ask-chain-after change-offer [] (change-args t b c) (change-drawn t b c) (change-chain t b c) k m δ

  ask-wider : Nat → Nat → Nat → Nat → Outcome (Nat × Nat)
  ask-wider t u b c = ask-chain-after wider-offer [] (wider-args t u b c) (wider-drawn t u b c) (wider-chain t u b c) k m δ
