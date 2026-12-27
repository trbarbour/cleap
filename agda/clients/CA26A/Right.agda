{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26A: the order of the evidence doesn't matter. Counted are the open keys of a list,
-- and a sum doesn't depend on the order of its parts. So for any report, whatever solver
-- made it, two orders give one verdict with one reason, and one settled outcome.
--
-- For two lists that are given as lists and not as a rearrangement, it is enough that each
-- has a key once and that they have the same keys.
module CA26A.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip; Report; found; walked; skipped; decisions; fuel; at-most; if-open)
open import CA18B.Hints using (size)
open import CA18B.Justified using (Known-key)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Verdict; too-little-fuel; judge; finish; ends; all-end; says; settle; settle-one)
open import CA20F.Support using (support)
open import CA20F.Use using (all-draws; the-sum's; ask-quick; ask; report-on)
open import CA22L.Cost using (Once; price; price-other; price-listed)
open import CA22O.Use using (Indexes)
open import CA23Q.Use using (ask-quick-one; ask-one; verdict-alone)
import CA23Q.Right as Q

------------------------------------------------------------------------
-- 1. The same list in another order

infix 4 _~_
data _~_ : List ID → List ID → Set where
  done : [] ~ []
  keep : {i : ID} {as bs : List ID} → as ~ bs → (i ∷ as) ~ (i ∷ bs)
  swap : {i j : ID} {as : List ID} → (i ∷ j ∷ as) ~ (j ∷ i ∷ as)
  _then_ : {as bs cs : List ID} → as ~ bs → bs ~ cs → as ~ cs
infixl 5 _then_

same-order : (as : List ID) → as ~ as
same-order []       = done
same-order (_ ∷ as) = keep (same-order as)

private
  either-way : (d e : Maybe Bool) (n : Nat) → if-open d (if-open e n) ≡ if-open e (if-open d n)
  either-way nothing  nothing  n = refl
  either-way nothing  (just _) n = refl
  either-way (just _) nothing  n = refl
  either-way (just _) (just _) n = refl

-- After any decisions, not only those that a search makes. The lists may repeat keys.
same-price : {as bs : List ID} → as ~ bs → (δ : Decisions) → price as δ ≡ price bs δ
same-price done                  δ = refl
same-price (keep {i} p)          δ = cong (if-open (decided i δ)) (same-price p δ)
same-price (swap {i} {j} {as})   δ = either-way (decided i δ) (decided j δ) (price as δ)
same-price (p then q)            δ = trans (same-price p δ) (same-price q δ)

------------------------------------------------------------------------
-- 2. Two lists with the same keys, each once

_Within_ : List ID → List ID → Set
as Within bs = (i : ID) → Known-key as i → Known-key bs i

private
  not-more : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  not-more zero    zero    p q = refl
  not-more (suc a) (suc b) p q = cong suc (not-more a b p q)
  not-more zero    (suc b) p ()
  not-more (suc a) zero    () q

  rest-within : {j : ID} (as bs : List ID) → (j ∷ as) Within bs → as Within bs
  rest-within as bs f i (x , p) = f i (inr x , p)

-- By CA22L's rule: deciding an open key takes one off each list that has it.
cheaper : (as bs : List ID) → Once as → Once bs → as Within bs → (δ : Decisions) → price as δ ≤ price bs δ
cheaper []       bs _       ob f δ = tt
cheaper (j ∷ as) bs (n , o) ob f δ = by (decided j δ) refl
  where
  rest = rest-within as bs f
  by : (d : Maybe Bool) → decided j δ ≡ d → if-open d (price as δ) ≤ price bs δ
  by (just _) e = cheaper as bs o ob rest δ
  by nothing  e = subst (suc (price as δ) ≤_) (sym (price-listed j true δ bs ob e (f j (inl tt , refl))))
    (subst (_≤ price bs ((j , true) ∷ δ)) (price-other j true δ as n) (cheaper as bs o ob rest ((j , true) ∷ δ)))

same-keys-price : (as bs : List ID) → Once as → Once bs → as Within bs → bs Within as → (δ : Decisions) → price as δ ≡ price bs δ
same-keys-price as bs oa ob f g δ = not-more _ _ (cheaper as bs oa ob f δ) (cheaper bs as ob oa g δ)

------------------------------------------------------------------------
-- 3. So one verdict for any report, with its reason, and one settled outcome

module _ (as bs : List ID) (same : (δ : Decisions) → price as δ ≡ price bs δ) {n : Nat} {A : Set} where

  private
    same-ends : (u : Skip n A) → ends (just as) u ≡ ends (just bs) u
    same-ends u = cong (λ p → at-most p (fuel u)) (same (decisions u))

  same-all-end : (us : List (Skip n A)) → all-end (just as) us ≡ all-end (just bs) us
  same-all-end []       = refl
  same-all-end (u ∷ us) = trans (cong (_&& all-end (just as) us) (same-ends u)) (cong (ends (just bs) u &&_) (same-all-end us))

  same-judge : (R : Report n A) → judge (just as) R ≡ judge (just bs) R
  same-judge R = cong (λ b → says {n} {A} (walked R) b too-little-fuel) (same-all-end (skipped R))

  same-settle : (us : List (Skip n A)) → settle (just as) us ≡ settle (just bs) us
  same-settle []       = refl
  same-settle (u ∷ us) = trans (cong (λ b → both (settle-one b u) (settle (just as) us)) (same-ends u)) (cong (both (settle-one (ends (just bs) u) u)) (same-settle us))

  same-finish : (R : Report n A) → finish (just as) R ≡ finish (just bs) R
  same-finish R = cong (λ s → outcome (found R) (both (walked R) s)) (same-settle (skipped R))

-- The two ways to say that the lists differ in their order only
order-is-free : {as bs : List ID} → as ~ bs → {n : Nat} {A : Set} (R : Report n A) → judge (just as) R ≡ judge (just bs) R
order-is-free {as} {bs} p = same-judge as bs (same-price p)

keys-are-enough : (as bs : List ID) → Once as → Once bs → as Within bs → bs Within as → {n : Nat} {A : Set} (R : Report n A) → judge (just as) R ≡ judge (just bs) R
keys-are-enough as bs oa ob f g = same-judge as bs (same-keys-price as bs oa ob f g)

------------------------------------------------------------------------
-- 4. For the users of CA20F and CA23Q: where the sum reads every key that was drawn, the
-- two kinds of evidence are one. Choosing the other one can't bring back a lost verdict.

ReadsAll : Route → Set
ReadsAll (hints-for t P) = support P ~ keys-of P
ReadsAll plain           = ⊤

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  one-evidence : ReadsAll (route o s γ) → ask-quick k m all-draws o s γ ≡ ask-quick k m the-sum's o s γ
  one-evidence = by (route o s γ)
    where
    open import CA20F.Use using (quick)
    by : (r : Route) → ReadsAll r → quick k m all-draws r (tree o s γ) ≡ quick k m the-sum's r (tree o s γ)
    by (hints-for t P) p = cong (found (report-on k m t P) ,_) (sym (order-is-free p (report-on k m t P)))
    by plain           _ = refl

  one-evidence-indexed : (x y : Indexes) → ReadsAll (route o s γ) → ask-quick-one k m x all-draws o s γ ≡ ask-quick-one k m y the-sum's o s γ
  one-evidence-indexed x y p = trans (Q.same-ask k m x all-draws o s γ) (trans (one-evidence p) (sym (Q.same-ask k m y the-sum's o s γ)))

  one-evidence-alone : (x y : Indexes) → ReadsAll (route o s γ) → verdict-alone k m x all-draws o s γ ≡ verdict-alone k m y the-sum's o s γ
  one-evidence-alone x y p = trans (Q.same-alone k m x all-draws o s γ) (trans (cong snd (one-evidence p)) (sym (Q.same-alone k m y the-sum's o s γ)))
