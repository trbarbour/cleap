{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B, the theorems. For every query, fuel, list of keys and evidence `first-loss` is
-- right about all budgets, and all three ways give the same answer.
module CA28B.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Prune using (Report; Skip; Told; not-known; walked; skipped) renaming (it-is to told-is)
open import CA18B.Hints using (size; key; hinted; items; unknown-of; among)
open import CA19F.Program using (Point; keys-of; keysᴱ)
open import CA19F.Client using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Client as Client
import CA19F.ClientRight as ClientRight
import CA19F.Package as Package
open import CA20F.Judge using (Verdict; it-is; unknown; judge; Why; why)
open import CA20F.Support using (support; read)
open import CA20F.Use using (Evidence; all-draws; priced; report-with)
import CA20F.Use as Short
open import CA22L.Cost using (Once; distinct-once)
open import CA22L.Judge using (judge-once; has-fuel; says-once)
open import CA22L.Right using (same-judge)
open import CA24P.Package using (forget)
import CA24P.Right as Copy
open import CA25A.Use using (unless; without; led-by)
import CA25A.Use as Safe
open import CA26O.Right using (module AnyList)
open import CA27C.Ahead using (Dominates; smaller-dominates; no-budget-no-skip)
open import CA27C.Right using (Knows; knows-too)
open import CA28B.Limit
open import CA28B.Search
open import CA28B.Use hiding (scan; halve; First; Loss; never; from)

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. The two facts for a query at its test, whatever lists the solver and the evidence have

module _ (m t : Nat) (P : Point) (v : Evidence) (ks : List ID) where

  private
    js = priced v P
    knows = knows-with m t P js ks

    to-knows : (w : Verdict) → is-known w ≡ true → Knows w
    to-knows (it-is _)   _ = tt
    to-knows (unknown _) ()
    from-knows : (w : Verdict) → Knows w → is-known w ≡ true
    from-knows (it-is _) _ = refl

  -- What is lost stays lost (CA27C).
  falls : Falls knows
  falls k l small e = from-knows (judge-once js m R) (knows-too js m R S (smaller-dominates (size ks) (key ks) k l small m h) (to-knows (judge-once js m S) e))
    where
    h = hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks
    R = report-with k m ks t P
    S = report-with l m ks t P

  -- Without a budget nothing is skipped, and the status is known (CA27C).
  at-zero : knows 0 ≡ true
  at-zero = by (walked R) (has-fuel js m) (skipped R) (why js) (no-budget-no-skip (size ks) (key ks) m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks))
    where
    R = report-with 0 m ks t P
    by : (w : Status) (b : Bool) (us : List (Skip (size ks) (Nat × Nat))) (y : Why) → us ≡ [] → is-known (says-once w b us y) ≡ true
    by cut       b     us  y e    = refl
    by exhausted true  us  y e    = refl
    by exhausted false .[] y refl = refl

  -- From the longest announcement on nothing changes.
  stays : (limit : Nat) → longest-announced ks m t P ≤ limit → Stays knows limit
  stays limit p k q = cong (λ R → is-known (judge-once js m R)) (same-report (size ks) (key ks) k limit m (hint-tree ks m t P) (≤-trans (longest-announced ks m t P) limit k p q) p)
    where
    ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
    ≤-trans zero    b       c       p q = tt
    ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  -- One question tells as much as all tests of the skipped subtrees.
  same-known : (k : Nat) → knows k ≡ is-known (judge js (report-with k m ks t P))
  same-known k = cong is-known (same-judge js m (report-with k m ks t P) (AnyList.alike k m t P ks js (AnyList.counts k m t P ks v)))

------------------------------------------------------------------------
-- 2. The three lists. None has a key twice. For the repaired one this is CA25A's proof, which
-- that step doesn't export.

private
  unknown-unless : (b : Bool) (i j : ID) (ks : List ID) → sameID i j ≡ b → unknown-of ks j ≡ nothing → (b ≡ true → ⊥) → unknown-of (i ∷ ks) j ≡ nothing
  unknown-unless true  i j ks e n h = ⊥-elim (h refl)
  unknown-unless false i j ks e n h = cong₂-among e n
    where
    cong₂-among : {b : Bool} {x : Maybe (Unknown (size ks))} → b ≡ false → x ≡ nothing → among i ks b x ≡ nothing
    cong₂-among refl refl = refl

  not-in : (j : ID) (k : ID) (ks : List ID) → unknown-of (k ∷ ks) j ≡ nothing → (sameID k j ≡ false) × (unknown-of ks j ≡ nothing)
  not-in j k ks = by (sameID k j) (unknown-of ks j)
    where
    by : (b : Bool) (x : Maybe (Unknown (size ks))) → among k ks b x ≡ nothing → (b ≡ false) × (x ≡ nothing)
    by true  _        ()
    by false nothing  _ = refl , refl
    by false (just _) ()

  gone : (i : ID) (ks : List ID) → unknown-of (without i ks) i ≡ nothing
  gone i []       = refl
  gone i (j ∷ ks) = by (sameID j i) refl
    where
    by : (b : Bool) → sameID j i ≡ b → unknown-of (unless b j (without i ks)) i ≡ nothing
    by true  e = gone i ks
    by false e = unknown-unless false j i (without i ks) e (gone i ks) λ ()

  still-out : (i j : ID) (ks : List ID) → unknown-of ks j ≡ nothing → unknown-of (without i ks) j ≡ nothing
  still-out i j []       e = refl
  still-out i j (k ∷ ks) e = let p , q = not-in j k ks e in by (sameID k i) p (still-out i j ks q)
    where
    by : (b : Bool) → sameID k j ≡ false → unknown-of (without i ks) j ≡ nothing → unknown-of (unless b k (without i ks)) j ≡ nothing
    by true  p q = q
    by false p q = unknown-unless false k j (without i ks) p q λ ()

  once-without : (i : ID) (ks : List ID) → Once ks → Once (without i ks)
  once-without i []       _       = tt
  once-without i (k ∷ ks) (e , o) = by (sameID k i)
    where
    by : (b : Bool) → Once (unless b k (without i ks))
    by true  = once-without i ks o
    by false = still-out i k ks e , once-without i ks o

  led-once : (as ks : List ID) → Once ks → Once (led-by as ks)
  led-once []      ks o = o
  led-once (i ∷ _) ks o = gone i ks , once-without i ks o

once-keys : (c : Keys) (P : Point) → Once (keys c P)
once-keys draws      P = distinct-once (keysᴱ (Point.scope P) (Point.numbers P))
once-keys the-sum    P = distinct-once (read (Point.numbers P) (items (Point.sum P)))
once-keys with-first P = led-once (keys-of P) (support P) (once-keys the-sum P)

module _ (c : Keys) (v : Evidence) (m : Nat) where

  known-at : Route → Nat → Bool
  known-at (hints-for t P) k = knows-with m t P (priced v P) (keys c P) k
  known-at plain           k = true

  -- The answer is right for every budget, however it is found.
  loss-right : (w : Way) (r : Route) → First (known-at r) (first-loss w c v m r)
  loss-right w plain = λ k → refl
  loss-right w (hints-for t P) = by w
    where
    ks = keys c P
    F  = falls m t P v ks
    far : Stays (knows-with m t P (priced v P) ks) (quick-limit P)
    far = stays m t P v ks (quick-limit P) (quick-is-enough ks (once-keys c P) m t P)
    near : Stays (knows-with m t P (priced v P) ks) (longest-announced ks m t P)
    near = stays m t P v ks (longest-announced ks m t P) (≤-refl (longest-announced ks m t P))
    by : (w : Way) → First (knows-with m t P (priced v P) ks) (first-loss w c v m (hints-for t P))
    by one-by-one      = scan-right _ (quick-limit P) far F
    by halving         = halve-right _ (quick-limit P) far F (at-zero m t P v ks)
    by halving-exactly = halve-right _ (longest-announced ks m t P) near F (at-zero m t P v ks)

  same-loss : (w u : Way) (r : Route) → first-loss w c v m r ≡ first-loss u c v m r
  same-loss w u r = one-answer (known-at r) _ _ (loss-right w r) (loss-right u r)

------------------------------------------------------------------------
-- 3. The landed clients

told : Told → Bool
told (told-is _) = true
told not-known   = false

private
  First-of : {f g : Nat → Bool} → ((k : Nat) → f k ≡ g k) → (a : Loss) → First g a → First f a
  First-of e never    h       = λ k → trans (e k) (h k)
  First-of e (from j) (h , g) = (λ k p → trans (e k) (h k p)) , λ k p → trans (e k) (g k p)

  forgotten : (w : Verdict) → told (forget w) ≡ is-known w
  forgotten (it-is _)   = refl
  forgotten (unknown _) = refl

module _ (m : Nat) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (w : Way) where

  -- CA19F's client. If it tells a status, that is the ordinary search's (ClientRight.told-right).
  client-loss : First (λ k → told (snd (Client.ask-quick k m o s γ))) (first-loss w draws all-draws m (route o s γ))
  client-loss = First-of (λ k → trans (cong (λ q → told (snd q)) (ClientRight.same-quick k m o s γ)) (by k (route o s γ))) _ (loss-right draws all-draws m w (route o s γ))
    where
    by : (k : Nat) (r : Route) {T : Tree (Nat × Nat)} → told (snd (Package.quick k m r T)) ≡ known-at draws all-draws m r k
    by k plain           = refl
    by k (hints-for t P) = trans (cong told (sym (Copy.same-says (keys-of P) k R))) (trans (forgotten (judge (just (keys-of P)) R)) (sym (same-known m t P all-draws (keys-of P) k)))
      where R = report-with k m (keys-of P) t P

  -- CA20F's client, with the sum's keys for the solver
  shorter-loss : (v : Evidence) → First (λ k → is-known (snd (Short.ask-quick k m v o s γ))) (first-loss w the-sum v m (route o s γ))
  shorter-loss v = First-of (λ k → by k (route o s γ)) _ (loss-right the-sum v m w (route o s γ))
    where
    by : (k : Nat) (r : Route) {T : Tree (Nat × Nat)} → is-known (snd (Short.quick k m v r T)) ≡ known-at the-sum v m r k
    by k plain           = refl
    by k (hints-for t P) = sym (same-known m t P v (support P) k)

  -- CA25A's repaired one
  safe-loss : (v : Evidence) → First (λ k → is-known (snd (Safe.ask-safe k m v o s γ))) (first-loss w with-first v m (route o s γ))
  safe-loss v = First-of (λ k → by k (route o s γ)) _ (loss-right with-first v m w (route o s γ))
    where
    by : (k : Nat) (r : Route) {T : Tree (Nat × Nat)} → is-known (snd (Safe.safe k m v r T)) ≡ known-at with-first v m r k
    by k plain           = refl
    by k (hints-for t P) = sym (same-known m t P v (Safe.safe-keys P) k)
