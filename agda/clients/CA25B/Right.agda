{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25B: on one report, the sum's keys as evidence never tell less than the keys of all
-- draws. A known status stays, an unknown one becomes known or keeps its reason.
--
-- The sum's keys are among those of the draws, and each list has a key once. So in every
-- skipped subtree at most as many of them are open. This is about the two lists and needs
-- nothing of the report. That the verdicts are right is CA20F's theorem and isn't used.
module CA25B.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Prune using (Skip; Report; walked; skipped; at-most; if-open; decisions; fuel)
open import CA15E.Sound using (Each)
open import CA18B.Hints using (size; key; unknown-of; Item; unit; at; items; count; keysᴺ)
open import CA18B.Justified using (Known-key; Coveredᴺ; covered-value)
open import CA19F.Program using (Point; keys-of; distinct; keysᴱ; unless-there)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Support using (support; read; read-at)
open import CA20F.Enough using (InItem; all-covered)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; too-little-fuel; judge; ends; all-end; says)
open import CA20F.Use using (all-draws; the-sum's; report-with; quick; ask-quick)
open import CA22L.Cost using (Once; distinct-once; price; price-other; price-listed)
open import CA22O.Use using (Indexes)
open import CA23Q.Use using (ask-quick-one; verdict-alone)
import CA23Q.Right as Q

private variable
  Γ Δ : Ctx

------------------------------------------------------------------------
-- 1. Two verdicts, the second one as good as the first or better

infix 4 _⊑_
data _⊑_ : Verdict → Verdict → Set where
  same-status : {s : Status} → it-is s ⊑ it-is s
  now-known   : {w : Why} {s : Status} → unknown w ⊑ it-is s
  same-reason : {w : Why} → unknown w ⊑ unknown w

keeps-status : {v w : Verdict} → v ⊑ w → (s : Status) → v ≡ it-is s → w ≡ it-is s
keeps-status same-status s e = e
keeps-status now-known   s ()
keeps-status same-reason s ()

keeps-reason : {v w : Verdict} → v ⊑ w → (y : Why) → w ≡ unknown y → v ≡ unknown y
keeps-reason same-status y ()
keeps-reason now-known   y ()
keeps-reason same-reason y e = e

------------------------------------------------------------------------
-- 2. The keys of the one list are in the other.

_Within_ : List ID → List ID → Set
as Within bs = (i : ID) → Known-key as i → Known-key bs i

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q
  ≤-trans (suc a) zero    c       () q
  ≤-trans (suc a) (suc b) zero    p ()

  ≤-self : (a : Nat) → a ≤ a
  ≤-self zero    = tt
  ≤-self (suc a) = ≤-self a

  tail-within : {j : ID} (as bs : List ID) → (j ∷ as) Within bs → as Within bs
  tail-within as bs f i (x , p) = f i (inr x , p)

-- Deciding a key that is open takes one off the longer list, and off the shorter one if it
-- is there. A decided key counts in neither.
fewer-open : (as bs : List ID) → Once as → Once bs → as Within bs → (δ : Decisions) → price as δ ≤ price bs δ
fewer-open []       bs _       ob f δ = tt
fewer-open (j ∷ as) bs (n , o) ob f δ = by (decided j δ) refl
  where
  by : (d : Maybe Bool) → decided j δ ≡ d → if-open d (price as δ) ≤ price bs δ
  by (just _) e = fewer-open as bs o ob (tail-within as bs f) δ
  by nothing  e = subst (suc (price as δ) ≤_) (sym (price-listed j true δ bs ob e (f j (inl tt , refl))))
    (subst (_≤ price bs ((j , true) ∷ δ)) (price-other j true δ as n) (fewer-open as bs o ob (tail-within as bs f) ((j , true) ∷ δ)))

------------------------------------------------------------------------
-- 3. Evidence from the shorter list, for any report

private
  at-most-less : (a b m : Nat) → a ≤ b → at-most b m ≡ true → at-most a m ≡ true
  at-most-less zero    b       m       p e = refl
  at-most-less (suc a) zero    m       () e
  at-most-less (suc a) (suc b) zero    p ()
  at-most-less (suc a) (suc b) (suc m) p e = at-most-less a b m p e

  -- Two tests, the second one true if the first one is
  says-better : {n : Nat} {A : Set} (w : Status) (b c : Bool) → (b ≡ true → c ≡ true) → says {n} {A} w b too-little-fuel ⊑ says {n} {A} w c too-little-fuel
  says-better cut       b     c     f = same-status
  says-better exhausted true  true  f = same-status
  says-better exhausted true  false f = ⊥-elim (absurd (f refl))
    where
    absurd : false ≡ true → ⊥
    absurd ()
  says-better exhausted false true  f = now-known
  says-better exhausted false false f = same-reason

  and-both : (a b c d : Bool) → (a ≡ true → c ≡ true) → (b ≡ true → d ≡ true) → (a && b) ≡ true → (c && d) ≡ true
  and-both true  b c     d f g e = by c (f refl)
    where
    by : (c : Bool) → c ≡ true → (c && d) ≡ true
    by true  _ = g e
    by false ()
  and-both false b c     d f g ()

module _ (as bs : List ID) (oa : Once as) (ob : Once bs) (f : as Within bs) {n : Nat} {A : Set} where

  all-end-too : (us : List (Skip n A)) → all-end (just bs) us ≡ true → all-end (just as) us ≡ true
  all-end-too []       e = refl
  all-end-too (u ∷ us) e = and-both (ends {n} {A} (just bs) u) (all-end (just bs) us) (ends {n} {A} (just as) u) (all-end (just as) us)
    (at-most-less (price as (decisions u)) (price bs (decisions u)) (fuel u) (fewer-open as bs oa ob f (decisions u))) (all-end-too us) e

  judged-better : (R : Report n A) → judge (just bs) R ⊑ judge (just as) R
  judged-better R = says-better {n} {A} (walked R) (all-end (just bs) (skipped R)) (all-end (just as) (skipped R)) (all-end-too (skipped R))

------------------------------------------------------------------------
-- 4. The sum's keys are among those of all draws. A number that the sum reads is one of the
-- point's numbers. The sum may read it more than once, and two numbers can share keys.

private
  distinct-within : (is : List ID) → distinct is Within is
  distinct-within (j ∷ is) i h = by (unknown-of (distinct is) j) h
    where
    later : Known-key (distinct is) i → Known-key (j ∷ is) i
    later h = let x , p = distinct-within is i h in inr x , p
    by : (m : Maybe (Unknown (size (distinct is)))) → Known-key (unless-there m j (distinct is)) i → Known-key (j ∷ is) i
    by (just _) h           = later h
    by nothing  (inl t , p) = inl tt , p
    by nothing  (inr x , p) = later (x , p)
  distinct-within []       i (() , _)

  in-either : (as bs cs : List ID) → as Within cs → bs Within cs → (as ++ bs) Within cs
  in-either []       bs cs f g i h           = g i h
  in-either (a ∷ as) bs cs f g i (inl _ , p) = f i (inl tt , p)
  in-either (a ∷ as) bs cs f g i (inr x , p) = in-either as bs cs (tail-within as cs f) g i (x , p)

  number-within : (ks : List ID) (a : Natᴸ) → Coveredᴺ ks a → keysᴺ a Within ks
  number-within ks zeroᴸ           c             i (() , _)
  number-within ks (sucᴸ a)        c             i h           = number-within ks a c i h
  number-within ks (choiceᴺ j l r) (k , cl , cr) i (inl _ , p) = subst (Known-key ks) p k
  number-within ks (choiceᴺ j l r) (k , cl , cr) i (inr x , p) = in-either (keysᴺ l) (keysᴺ r) ks (number-within ks l cl) (number-within ks r cr) i (x , p)
  number-within ks failᴺ           c             i (() , _)

  read-within : (ks : List ID) (γ : Envᴸ Γ) (us : List (Item Γ)) → Each (InItem ks γ) us → read γ us Within ks
  read-within ks γ []          h       i (() , _)
  read-within ks γ (unit ∷ us) (_ , h) = read-within ks γ us h
  read-within ks γ (at x ∷ us) (c , h) = by (count γ x us)
    where
    by : (n : Nat) → read-at γ n (keysᴺ (valueᴸ x γ)) (read γ us) Within ks
    by zero    = in-either (keysᴺ (valueᴸ x γ)) (read γ us) ks (number-within ks (valueᴸ x γ) c) (read-within ks γ us h)
    by (suc _) = read-within ks γ us h

  each-item : (ks : List ID) (P : Point) → ((x : _) → Coveredᴺ ks (valueᴸ x (Point.numbers P))) → (us : List (Item (Point.scope P))) → Each (InItem ks (Point.numbers P)) us
  each-item ks P f []          = tt
  each-item ks P f (unit ∷ us) = tt , each-item ks P f us
  each-item ks P f (at x ∷ us) = f x , each-item ks P f us

sum-within : (P : Point) → support P Within keys-of P
sum-within P i h = read-within (keys-of P) (Point.numbers P) (items (Point.sum P)) (each-item (keys-of P) P (covered-value (keys-of P) (Point.numbers P) (all-covered P)) (items (Point.sum P)))
  i (distinct-within (read (Point.numbers P) (items (Point.sum P))) i h)

once-sum : (P : Point) → Once (support P)
once-sum P = distinct-once (read (Point.numbers P) (items (Point.sum P)))

once-draws : (P : Point) → Once (keys-of P)
once-draws P = distinct-once (keysᴱ (Point.scope P) (Point.numbers P))

------------------------------------------------------------------------
-- 5. For a point and any report, whatever its solver knew

sum's-better : (P : Point) {n : Nat} {A : Set} (R : Report n A) → judge (just (keys-of P)) R ⊑ judge (just (support P)) R
sum's-better P = judged-better (support P) (keys-of P) (once-sum P) (once-draws P) (sum-within P)

-- For each skipped subtree by itself
sum's-fewer : (P : Point) (δ : Decisions) → price (support P) δ ≤ price (keys-of P) δ
sum's-fewer P = fewer-open (support P) (keys-of P) (once-sum P) (once-draws P) (sum-within P)

------------------------------------------------------------------------
-- 6. For the users of CA20F and CA23Q. The solver has the sum's keys for both.

module _ (k m : Nat) where

  route-better : (r : Route) (T : Tree (Nat × Nat)) → snd (quick k m all-draws r T) ⊑ snd (quick k m the-sum's r T)
  route-better (hints-for t P) T = sum's-better P (report-with k m (support P) t P)
  route-better plain           T = same-status

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    better : snd (ask-quick k m all-draws o s γ) ⊑ snd (ask-quick k m the-sum's o s γ)
    better = route-better (route o s γ) (tree o s γ)

    private
      carry : {v v′ w w′ : Verdict} → v ≡ v′ → w ≡ w′ → v′ ⊑ w′ → v ⊑ w
      carry refl refl h = h

      second : {p q : List (Nat × Nat) × Verdict} → p ≡ q → snd p ≡ snd q
      second refl = refl

    -- With CA23Q's one test, and any choice of its indexes for each of the two
    better-one : (x y : Indexes) → snd (ask-quick-one k m x all-draws o s γ) ⊑ snd (ask-quick-one k m y the-sum's o s γ)
    better-one x y = carry (second (Q.same-ask k m x all-draws o s γ)) (second (Q.same-ask k m y the-sum's o s γ)) better

    better-alone : (x y : Indexes) → verdict-alone k m x all-draws o s γ ⊑ verdict-alone k m y the-sum's o s γ
    better-alone x y = carry (Q.same-alone k m x all-draws o s γ) (Q.same-alone k m y the-sum's o s γ) better
