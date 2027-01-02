{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R: better limits at the handoff never cost a solve, also if several regions share the budget (`never-dearer`). CA38D proves this for one direct
-- count, and left the regions open: what one region saves goes to the next one, and that one can pay more than before. All together they don't.
--
-- The reason is one inequality for each region. With a budget b it pays f, and with better limits and a budget b′ of at least b it pays f′. Then
--     f′ + b ≤ f + b′,
-- so what it pays more is covered by what it has more (`one-region`). The sum over the regions keeps this inequality (`all-regions`).
--   A sound ledger and safe limits are needed in one place: whether the count as a whole has ended already at the handoff.
module CA38R.Fewer where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; _≤ᵇ_ ; choose ; smaller ; smaller-greatest ; smaller-fits ; Means ; tested ; test-true ; difference-least)
open import CA13H.Language using (Val ; Var)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-zero ; +-suc ; +-comm ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA32D.Many using (Choice)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions ; limits-in ; plus)
open import CA36R.Right using (module For)
open import CA37G.Packed using (State ; Work ; done ; still ; work ; low ; high ; paid ; empty ; started ; turn ; go ; next ; step ; members ; solved-one) renaming (lowest to least ; highest to greatest)
open import CA37R.Parts
open import CA37R.PartsRight using (Inside ; pays-no-more ; begun-good ; Good-parts ; part-inside ; nothing-at-first)

private variable
  j n : Nat

-- k′ lies within k.
Within : (k′ k : Limits) → Set
Within k′ k = (lowest k ≤ lowest k′) × (highest k′ ≤ highest k)

------------------------------------------------------------------------
-- 1. Numbers and limits

private
  is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-below zero    b       _ = tt
  is-below (suc a) (suc b) e = is-below a b e

  -- The same amount on both sides
  less-both : (c a b : Nat) → c + a ≤ c + b → a ≤ b
  less-both zero    a b l = l
  less-both (suc c) a b l = less-both c a b l

  up : (a : Nat) → a ≤ suc a
  up zero    = tt
  up (suc a) = up a

  more-before : (a b : Nat) → b ≤ a + b
  more-before a b = subst (b ≤_) (+-comm b a) (≤-more b a)

  covers : (k m : Nat) → k ≤ m → k + (m - k) ≡ m
  covers zero    m       _ = refl
  covers (suc k) (suc m) l = cong suc (covers k m l)

  larger-up : (a b c d : Nat) → a ≤ b → c ≤ d → larger a c ≤ larger b d
  larger-up a b c d l m = by (a ≤ᵇ c) (b ≤ᵇ d) (tested b d)
    where
    by : (p q : Bool) → Means b d q → choose p c a ≤ choose q d b
    by true  true  _ = m
    by true  false n = ≤-trans c d b m (≤-trans d (suc d) b (up d) n)
    by false true  n = ≤-trans a b d l n
    by false false _ = l

  smaller-up : (a b c d : Nat) → a ≤ b → c ≤ d → smaller a c ≤ smaller b d
  smaller-up a b c d l m = smaller-greatest b d (smaller a c) (≤-trans (smaller a c) a b (fst fits) l) (≤-trans (smaller a c) c d (snd fits) m)
    where fits = smaller-fits a c (smaller a c) (≤-refl (smaller a c))

  difference-up : (a b c : Nat) → a ≤ b → (a - c) ≤ (b - c)
  difference-up a       b       zero    l = l
  difference-up zero    b       (suc c) l = tt
  difference-up (suc a) (suc b) (suc c) l = difference-up a b c l

  still-met : (k′ k : Limits) → Within k′ k → meets k ≡ true → meets k′ ≡ true
  still-met k′ k (l , h) m = test-true (highest k′) (lowest k′) (≤-trans (highest k′) (highest k) (lowest k′) h (≤-trans (highest k) (lowest k) (lowest k′) (is-below (highest k) (lowest k) m) l))

  within-plus : {k′ k l′ l : Limits} → Within k′ k → Within l′ l → Within (plus k′ l′) (plus k l)
  within-plus {k′} {k} {l′} {l} (a , b) (c , d) = ≤-plus (lowest k) (lowest k′) (lowest l) (lowest l′) a c , ≤-plus (highest k′) (highest k) (highest l′) (highest l) b d

  within-both : (k′ k l′ l : Limits) → Within k′ k → Within l′ l → Within (narrower k′ l′) (narrower k l)
  within-both k′ k l′ l (a , b) (c , d) = larger-up (lowest k) (lowest k′) (lowest l) (lowest l′) a c , smaller-up (highest k′) (highest k) (highest l′) (highest l) b d

  -- What is left for a region, if the whole has better limits
  within-left : (w′ w o k : Limits) → Within w′ w → Within (left-by w′ o k) (left-by w o k)
  within-left w′ w o k (a , b) = larger-up (lowest k) (lowest k) (lowest w - highest o) (lowest w′ - highest o) (≤-refl (lowest k)) (difference-up (lowest w) (lowest w′) (highest o) a)
                               , smaller-up (highest k) (highest k) (highest w′ - lowest o) (highest w - lowest o) (≤-refl (highest k)) (difference-up (highest w′) (highest w) (lowest o) b)

------------------------------------------------------------------------
-- 2. One direct count with two budgets

private
  pays-on : (g : Nat) (W : Work {j}) (l h p e : Nat) → p ≤ paid (go g W l h p e)
  pays-on zero    W         l h p e = ≤-refl p
  pays-on (suc g) (done s)  l h p e = ≤-refl p
  pays-on (suc g) (still W) l h p e with step W
  ... | solved-one x V = ≤-trans p (suc p) (paid (go g V l h (suc p) (x + e))) (up p) (pays-on g V l h (suc p) (x + e))

  -- A larger budget pays at most the difference more, from any limits.
  by-the-difference : (b b′ : Nat) → b ≤ b′ → (W : Work {j}) (l h l′ h′ p e e′ : Nat) → paid (go b′ W l′ h′ p e′) + b ≤ paid (go b W l h p e) + b′
  by-the-difference zero    b′       m W         l h l′ h′ p e e′ = subst (paid (go b′ W l′ h′ p e′) + 0 ≤_) (+-comm b′ p) (subst (_≤ b′ + p) (sym (+-zero (paid (go b′ W l′ h′ p e′)))) (pays-no-more b′ W l′ h′ p e′))
  by-the-difference (suc b) (suc b′) m (done s)  l h l′ h′ p e e′ = ≤-plus p p (suc b) (suc b′) (≤-refl p) m
  by-the-difference (suc b) (suc b′) m (still W) l h l′ h′ p e e′ with step W
  ... | solved-one x V = subst (λ k → paid (go b′ V l′ h′ (suc p) (x + e′)) + suc b ≤ k) (sym (+-suc (paid (go b V l h (suc p) (x + e))) b′))
                           (subst (_≤ suc (paid (go b V l h (suc p) (x + e)) + b′)) (sym (+-suc (paid (go b′ V l′ h′ (suc p) (x + e′))) b)) (by-the-difference b b′ m V l h l′ h′ (suc p) (x + e) (x + e′)))

module _ {j n : Nat} (as : Family (Block j) n) where
  private
    start : List (Var n) → Limits → State {j}
    start g k = started (lowest k) (highest k) (blocks-of as g)

  -- What a region pays that is opened with these limits and gets this budget
  costs : List (Var n) → Nat → Limits → Nat
  costs g b k = choose (meets k) 0 (paid (turn b (start g k)))

  private
    turn-pays : (b : Nat) (S : State {j}) → paid (turn b S) ≤ b + paid S
    turn-pays b S = by (high S ≤ᵇ low S)
      where
      by : (c : Bool) → paid (choose c S (go b (work S) (low S) (high S) (paid S) (empty S))) ≤ b + paid S
      by true  = more-before b (paid S)
      by false = pays-no-more b (work S) (low S) (high S) (paid S) (empty S)

    costs-within : (g : List (Var n)) (b : Nat) (k : Limits) → costs g b k ≤ b
    costs-within g b k = by (meets k)
      where
      by : (c : Bool) → choose c 0 (paid (turn b (start g k))) ≤ b
      by true  = tt
      by false = subst (paid (turn b (start g k)) ≤_) (+-zero b) (turn-pays b (start g k))

  one-region : (g : List (Var n)) (b b′ : Nat) → b ≤ b′ → (k′ k : Limits) → Within k′ k → costs g b′ k′ + b ≤ costs g b k + b′
  one-region g b b′ m k′ k i@(a , z) = by (meets k′) refl (meets k) refl
    where
    W  = next 0 (members (blocks-of as g))
    S  = start g k
    S′ = start g k′
    nothing-more : (f : Nat) → b ≤ f + b′
    nothing-more f = ≤-trans b b′ (f + b′) m (more-before f b′)
    both-open : (c : Bool) → (high S′ ≤ᵇ low S′) ≡ c → (d : Bool) → (high S ≤ᵇ low S) ≡ d →
                paid (choose c S′ (go b′ W (low S′) (high S′) 0 0)) + b ≤ paid (choose d S (go b W (low S) (high S) 0 0)) + b′
    both-open true  _ d     _ = nothing-more _
    both-open false e true  f = ⊥-elim (no (trans (sym e) (still-met (from-to (low S′) (high S′)) (from-to (low S) (high S))
        (larger-up (lowest k) (lowest k′) (least W) (least W) a (≤-refl (least W)) , smaller-up (highest k′) (highest k) (greatest W) (greatest W) z (≤-refl (greatest W))) f)))
      where
      no : false ≡ true → ⊥
      no ()
    both-open false _ false _ = by-the-difference b b′ m W (low S) (high S) (low S′) (high S′) 0 0 0
    by : (c : Bool) → meets k′ ≡ c → (d : Bool) → meets k ≡ d → choose c 0 (paid (turn b′ S′)) + b ≤ choose d 0 (paid (turn b S)) + b′
    by true  _ d     _ = nothing-more _
    by false e true  f = ⊥-elim (no (trans (sym e) (still-met k′ k i f)))
      where
      no : false ≡ true → ⊥
      no ()
    by false _ false _ = both-open (high S′ ≤ᵇ low S′) refl (high S ≤ᵇ low S) refl

------------------------------------------------------------------------
-- 3. All regions, with one budget

  private
    first-then : (g : List (Var n)) (b : Nat) (k : Limits) (ps : List (Part j)) →
                 paid-in-all (pay b (open-part as g k ∷ ps)) ≡ costs g b k + paid-in-all (pay (b - costs g b k) ps)
    first-then g b k ps = by (meets k)
      where
      by : (c : Bool) → paid-in-all (pay b (choose c (shut k) (going (start g k)) ∷ ps)) ≡ choose c 0 (paid (turn b (start g k))) + paid-in-all (pay (b - choose c 0 (paid (turn b (start g k)))) ps)
      by true  = refl
      by false = refl

    -- What one region pays more, the others have less.
    add-region : (b b′ f f′ T T′ : Nat) → f ≤ b → f′ ≤ b′ → f′ + b ≤ f + b′ → ((b - f) ≤ (b′ - f′) → T′ + (b - f) ≤ T + (b′ - f′)) → (f′ + T′) + b ≤ (f + T) + b′
    add-region b b′ f f′ T T′ l l′ m rest = subst (_≤ (f + T) + b′) (sym left-side) (subst ((f + f′) + (T′ + (b - f)) ≤_) (sym right-side) (≤-plus (f + f′) (f + f′) (T′ + (b - f)) (T + (b′ - f′)) (≤-refl (f + f′)) (rest left-more)))
      where
      r  = b - f
      r′ = b′ - f′
      left-side : (f′ + T′) + b ≡ (f + f′) + (T′ + r)
      left-side = trans (cong ((f′ + T′) +_) (sym (covers f b l))) (arrange (f ∷ f′ ∷ T′ ∷ r ∷ []) ((# 1 ⊕ # 2) ⊕ (# 0 ⊕ # 3)) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) refl)
      right-side : (f + T) + b′ ≡ (f + f′) + (T + r′)
      right-side = trans (cong ((f + T) +_) (sym (covers f′ b′ l′))) (arrange (f ∷ f′ ∷ T ∷ r′ ∷ []) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) refl)
      left-more : r ≤ r′
      left-more = difference-least b f r′ (less-both f′ b (f + r′) (subst (f′ + b ≤_) (trans (cong (f +_) (sym (covers f′ b′ l′))) (arrange (f ∷ f′ ∷ r′ ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)) m))

  module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where
    private
      limits-for : List (List (Var n)) → List (List (Var n) × Limits)
      limits-for = each-region which ns t

    all-regions : (w′ w o : Limits) → Within w′ w → (gs : List (List (Var n))) (b b′ : Nat) → b ≤ b′ →
                  paid-in-all (pay b′ (opened as w′ o (limits-for gs))) + b ≤ paid-in-all (pay b (opened as w o (limits-for gs))) + b′
    all-regions w′ w o i []       b b′ m = m
    all-regions w′ w o i (g ∷ gs) b b′ m = subst (λ x → x + b ≤ paid-in-all (pay b (opened as w o (limits-for (g ∷ gs)))) + b′) (sym (first-then g b′ k′ later′))
      (subst (λ x → (costs g b′ k′ + paid-in-all (pay (b′ - costs g b′ k′) later′)) + b ≤ x + b′) (sym (first-then g b k later))
        (add-region b b′ (costs g b k) (costs g b′ k′) (paid-in-all (pay (b - costs g b k) later)) (paid-in-all (pay (b′ - costs g b′ k′) later′)) (costs-within g b k) (costs-within g b′ k′)
          (one-region g b b′ m k′ k (within-left w′ w (plus o R) K i)) (all-regions w′ w (plus o K) i gs (b - costs g b k) (b′ - costs g b′ k′))))
      where
      K      = limits-in which ns t g
      R      = sum-of as (limits-for gs)
      k      = left-by w (plus o R) K
      k′     = left-by w′ (plus o R) K
      later  = opened as w (plus o K) (limits-for gs)
      later′ = opened as w′ (plus o K) (limits-for gs)

------------------------------------------------------------------------
-- 4. The whole count

  module _ (which : {m : Nat} → Choice m) (t : Ledger n) (s : For.T.Sound j as t) (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      N = each tuples as
      limits-for = each-region which N t

      inside-met : (k′ l : Limits) (v : Nat) → Inside k′ v → meets k′ ≡ true → Inside l v → Within k′ l
      inside-met k′ l v (a , b) m (c , d) = ≤-trans (lowest l) v (lowest k′) c (≤-trans v (highest k′) (lowest k′) b M) , ≤-trans (highest k′) v (highest l) (≤-trans (highest k′) (lowest k′) v M a) d
        where M = is-below (highest k′) (lowest k′) m

      -- Each region begins with limits that are no wider. If one has ended by the better limits, they are its number.
      begins-within : (w′ w o : Limits) → Within w′ w → (gs : List (List (Var n))) → Good-parts which as gs (opened as w′ o (limits-for gs)) → Good-parts which as gs (opened as w o (limits-for gs)) →
                      Within (together (opened as w′ o (limits-for gs))) (together (opened as w o (limits-for gs)))
      begins-within w′ w o i []       _         _       = tt , tt
      begins-within w′ w o i (g ∷ gs) (h′ , H′) (h , H) = within-plus {limits-of p′} {limits-of p} {together later′} {together later} (by (meets k′) refl (meets k) refl) (begins-within w′ w (plus o K) i gs H′ H)
        where
        K      = limits-in which N t g
        R      = sum-of as (limits-for gs)
        k      = left-by w (plus o R) K
        k′     = left-by w′ (plus o R) K
        p      = open-part as g k
        p′     = open-part as g k′
        later  = opened as w (plus o K) (limits-for gs)
        later′ = opened as w′ (plus o K) (limits-for gs)
        W      = next 0 (members (blocks-of as g))
        V      = D.union-of (blocks-of as g)
        v      = size (fst V)
        in′ : Inside (limits-of p′) v
        in′ = part-inside (blocks-of as g) (fst V) (snd V) p′ h′
        in₀ : Inside (limits-of p) v
        in₀ = part-inside (blocks-of as g) (fst V) (snd V) p h
        j′ : Within k′ k
        j′ = within-left w′ w (plus o R) K i
        by : (c : Bool) → meets k′ ≡ c → (d : Bool) → meets k ≡ d → Within (limits-of p′) (limits-of p)
        by true  e d     f = inside-met (limits-of p′) (limits-of p) v in′ (trans (cong (λ c → meets (limits-of (choose c (shut k′) (going (start g k′))))) e) e) in₀
        by false e true  f = ⊥-elim (no (trans (sym e) (still-met k′ k j′ f)))
          where
          no : false ≡ true → ⊥
          no ()
        by false e false f = subst₂ (λ c d → Within (limits-of (choose c (shut k′) (going (start g k′)))) (limits-of (choose d (shut k) (going (start g k))))) (sym e) (sym f)
            (larger-up (lowest k) (lowest k′) (least W) (least W) (fst j′) (≤-refl (least W)) , smaller-up (highest k′) (highest k) (greatest W) (greatest W) (snd j′) (≤-refl (greatest W)))
          where
          subst₂ : {A B : Set} (P : A → B → Set) {a b : A} {c d : B} → a ≡ b → c ≡ d → P a c → P b d
          subst₂ P refl refl x = x

    begun-within : (w′ w : Limits) → Within w′ w → Inside w′ (size us) → Inside w (size us) → Within (whole (begun which as N t w′)) (whole (begun which as N t w))
    begun-within w′ w i h′ h = within-both w′ w (together (opened as w′ (from-to 0 0) (limits-for (regions t)))) (together (opened as w (from-to 0 0) (limits-for (regions t)))) i
      (begins-within w′ w (from-to 0 0) i (regions t) (snd (begun-good which as t s us U w′ h′)) (snd (begun-good which as t s us U w h)))

    -- With the same budget
    never-dearer : (w′ w : Limits) → Within w′ w → Inside w′ (size us) → Inside w (size us) → (b : Nat) →
                   paid-in-all (parts (direct b (begun which as N t w′))) ≤ paid-in-all (parts (direct b (begun which as N t w)))
    never-dearer w′ w i h′ h b = by (meets (whole c′)) refl (meets (whole c)) refl
      where
      c  = begun which as N t w
      c′ = begun which as N t w′
      by : (d′ : Bool) → meets (whole c′) ≡ d′ → (d : Bool) → meets (whole c) ≡ d →
           paid-in-all (parts (choose d′ c′ (seen (whole c′) (pay b (parts c′))))) ≤ paid-in-all (parts (choose d c (seen (whole c) (pay b (parts c)))))
      by true  _ d     _ = subst (_≤ paid-in-all (parts (choose d c (seen (whole c) (pay b (parts c)))))) (sym (nothing-at-first which as N t w′)) tt
      by false e true  f = ⊥-elim (no (trans (sym e) (still-met (whole c′) (whole c) (begun-within w′ w i h′ h) f)))
        where
        no : false ≡ true → ⊥
        no ()
      by false _ false _ = less-both b (paid-in-all (pay b (parts c′))) (paid-in-all (pay b (parts c)))
        (subst₂ (+-comm (paid-in-all (pay b (parts c′))) b) (+-comm (paid-in-all (pay b (parts c))) b) (all-regions which N t w′ w (from-to 0 0) i (regions t) b b (≤-refl b)))
        where
        subst₂ : {a b c d : Nat} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
        subst₂ refl refl l = l
