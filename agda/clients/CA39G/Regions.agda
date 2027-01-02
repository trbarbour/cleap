{-# OPTIONS --safe --cubical-compatible #-}

module CA39G.Regions where

open import Kics.Base
open import Kics.Bag using (cong; sym; trans; subst)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (smaller; _≤ᵇ_; tested; difference-covers)
open import CA13H.Language using (Var)
open import CA23F.Numbers using (≤-refl; ≤-trans; ≤-plus; +-assoc; +-comm)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits; from-to; lowest; highest; larger)
open import CA36D.Regions using (plus)
open import CA37R.Parts
open import CA39G.One

private variable
  n j : Nat

Entries : Nat → Set
Entries n = List (List (Var n) × Limits)

diff : (a b c : Nat) → a ≤ b → (a - c) ≤ (b - c)
diff a b zero p = p
diff zero b (suc c) p = tt
diff (suc a) (suc b) (suc c) p = diff a b c p

local-bound : (a b h : Nat) → a ≤ b → Bound a (smaller h a) (smaller h b)
local-bound a b h p = mins h h a b (≤-refl h) p , by (h ≤ᵇ a) (tested h a)
  where
  open import CA13D.Arithmetic using (choose; Means; test-true)
  by : (z : Bool) → Means h a z → (choose z h a ≡ smaller h b) ⊎ (a ≤ choose z h a)
  by false _ = inr (≤-refl a)
  by true r rewrite test-true h b (≤-trans h a b r p) = inl refl

paid-head : (p : Part j) (ps : List (Part j)) (g : Nat) →
  together (pay g (p ∷ ps)) ≡ plus (after g p) (together (pay (next-credit g p) ps))
paid-head (shut _) ps g = refl
paid-head (going _) ps g = refl

module _ (as : Family (Block j) n) where

  -- The old sum contains only the raw ledger limits. Each new part
  -- starts with at least its ledger lower endpoint.
  floor-of : (w o : Limits) (gs : Entries n) →
    lowest (sum-of as gs) ≤ lowest (together (opened as w o gs))
  floor-of w o [] = tt
  floor-of w o ((xs , k) ∷ gs) =
    ≤-plus (lowest k) (lowest (limits-of p)) (lowest (sum-of as gs)) (lowest (together ps))
      (≤-trans (lowest k) (lowest v) (lowest (limits-of p)) (fst (both (lowest k) (lowest w - highest rest)))
        (base as xs (lowest v) (highest v))) (floor-of w (plus o k) gs)
    where
    rest = plus o (sum-of as gs)
    v = left-by w rest k
    p = open-part as xs v
    ps = opened as w (plus o k) gs

  -- If the capped total is still open then a new local upper endpoint
  -- cannot meet its lower endpoint. Otherwise adding back the other
  -- ledger lows already accounts for the entire capped total.
  compare : (l a b : Nat) → a ≤ b → (o : Limits) (gs : Entries n) (g : Nat) →
    let ps = opened as (from-to l a) o gs
        qs = opened as (from-to l b) o gs
    in Under a (lowest o + lowest (together ps)) →
       Rel (together ps) (together qs) × Rel (together (pay g ps)) (together (pay g qs))
  compare l a b h o [] g u = (refl , tt) , refl , tt
  compare l a b h o ((xs , k) ∷ gs) g u = start , finish
    where
    wa = from-to l a
    wb = from-to l b
    rest = plus o (sum-of as gs)
    va = left-by wa rest k
    vb = left-by wb rest k
    p = open-part as xs va
    q = open-part as xs vb
    ps = opened as wa (plus o k) gs
    qs = opened as wb (plus o k) gs
    pl = lowest (limits-of p)
    ol = lowest o
    sl = lowest (sum-of as gs)
    tl = lowest (together ps)
    free : Under (a - lowest rest) pl
    free m = u (subst (a ≤_) (+-assoc ol pl tl)
      (≤-trans a ((ol + sl) + pl) ((ol + pl) + tl) (difference-covers a (ol + sl) pl m)
        (subst (_≤ ((ol + pl) + tl)) (swap ol pl sl)
          (≤-plus (ol + pl) (ol + pl) sl tl (≤-refl (ol + pl)) (floor-of wa (plus o k) gs)))))
      where
      swap : (i j k : Nat) → (i + j) + k ≡ (i + k) + j
      swap i j k = trans (+-assoc i j k) (trans (cong (i +_) (+-comm j k)) (sym (+-assoc i k j)))
    less : Under a ((ol + lowest k) + tl)
    less m = u (subst (a ≤_) (+-assoc ol pl tl) (≤-trans a ((ol + lowest k) + tl) ((ol + pl) + tl) m
      (≤-plus (ol + lowest k) (ol + pl) tl tl
        (≤-plus ol ol (lowest k) pl (≤-refl ol)
          (≤-trans (lowest k) (lowest va) pl (fst (both (lowest k) (l - highest rest)))
            (base as xs (lowest va) (highest va)))) (≤-refl tl))))
    one : Aligned g p q
    one = parallel as xs g (lowest va) (highest va) (highest vb) (a - lowest rest)
      (local-bound (a - lowest rest) (b - lowest rest) (highest k) (diff a b (lowest rest) h)) free
    more = compare l a b h (plus o k) gs (next-credit g p) less
    start = add (limits-of p) (limits-of q) (together ps) (together qs) (fst one) (fst more)
    finish : Rel (together (pay g (p ∷ ps))) (together (pay g (q ∷ qs)))
    finish rewrite paid-head p ps g | paid-head q qs g | sym (fst (snd one)) =
      add (after g p) (after g q) (together (pay (next-credit g p) ps)) (together (pay (next-credit g p) qs))
        (snd (snd one)) (snd more)
