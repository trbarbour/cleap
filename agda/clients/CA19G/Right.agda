{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G: tools that agree with the landed ones, question by question, give the same
-- hinted tree and the same settled outcome. So every theorem of CA18B holds for them. The
-- index, the summaries and both together agree.
module CA19G.Right where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong)
open import Kics.Runtime using (ID; Tree; ret; choice; fail; Decisions; decided; Status; cut; exhausted; both; Outcome; outcome)
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ; Pairᴸ; observePair)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; here; there; nat; _⊗_)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Prune hiding (result)
open import CA15E.Sound using (begin)
open import CA18B.Syntax using (Sum)
open import CA18B.Numbers using (Range; range; shift; Bits; needed)
open import CA18B.Hints
open import CA19G.Index
open import CA19G.Summary
open import CA19G.Tools

private variable
  Γ : Ctx

private
  two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

------------------------------------------------------------------------
-- 1. Agreement, and that each change keeps it

record Agrees (γ : Envᴸ Γ) (ks : List ID) (T : Tools Γ ks) : Set where
  constructor agrees
  field
    one-same   : (i : ID) → find-one T i ≡ unknown-of ks i
    all-same   : (i : ID) (b : Bool) → find-all T i b ≡ bindings (key ks) i b (vars (size ks))
    range-same : (x : Var Γ nat) → range-of T x ≡ range (valueᴸ x γ)
    bits-same  : (p : Range) (c r : Nat) (x : Var Γ nat) → needs T p c r x ≡ needed (fits p c r) (valueᴸ x γ)
open Agrees

value-summed : (x : Var Γ nat) (γ : Envᴸ Γ) → valueˢ x (summaries Γ γ) ≡ summed (valueᴸ x γ)
value-summed here                  γ       = refl
value-summed (there {σ = nat} x)   (γ , _) = value-summed x γ
value-summed (there {σ = _ ⊗ _} x) (γ , _) = value-summed x γ

module _ (γ : Envᴸ Γ) (ks : List ID) where

  plain-agrees : Agrees γ ks (plain-tools γ ks)
  plain-agrees = agrees (λ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ _ _ _ → refl)

  -- Hits and misses
  index-agrees : {T : Tools Γ ks} → Agrees γ ks T → Agrees γ ks (with-index ks (index ks λ x → x) T)
  index-agrees a = agrees (lookup-right ks) (tells-right ks) (range-same a) (bits-same a)

  summaries-agree : {T : Tools Γ ks} → Agrees γ ks T → Agrees γ ks (with-summaries ks (summaries Γ γ) T)
  summaries-agree a = agrees (one-same a) (all-same a)
    (λ x → trans (cong kept (value-summed x γ)) (kept-right (valueᴸ x γ)))
    (λ p c r x → trans (cong (bits-of (fits p c r) (fits-misses p c r)) (value-summed x γ))
                       (bits-right (fits p c r) (fits-misses p c r) (fits-misses-right p c r) (valueᴸ x γ)))

  tools-agree : (indexed ranged : Bool) → Agrees γ ks (tools indexed ranged γ ks)
  tools-agree false false = plain-agrees
  tools-agree false true  = summaries-agree plain-agrees
  tools-agree true  false = index-agrees plain-agrees
  tools-agree true  true  = index-agrees (summaries-agree plain-agrees)

------------------------------------------------------------------------
-- 2. The same tree with the same hints

module _ {γ : Envᴸ Γ} {ks : List ID} {T : Tools Γ ks} (a : Agrees γ ks T) where

  open Hints T γ

  atoms-same : (bs : List (ID × Bool)) → atomsᵀ bs ≡ atoms ks bs
  atoms-same []             = refl
  atoms-same ((i , b) ∷ bs) = two (λ m cs → atom m b cs) (one-same a i) (atoms-same bs)

  announce-same : (bs : Bits) → announceᵀ bs ≡ announce ks bs
  announce-same nothing   = refl
  announce-same (just bs) = atoms-same bs

  count-same : (x : Var Γ nat) (us : List (Item Γ)) → countᵀ x us ≡ count γ x us
  count-same x []          = refl
  count-same x (unit ∷ us) = count-same x us
  count-same x (at y ∷ us) = cong (one-more (same x y)) (count-same x us)

  others-same : (x : Var Γ nat) (us : List (Item Γ)) → othersᵀ x us ≡ others γ x us
  others-same x []          = refl
  others-same x (unit ∷ us) = cong shift (others-same x us)
  others-same x (at y ∷ us) = by (same x y)
    where
    by : (b : Bool) → others-atᵀ b y (othersᵀ x us) ≡ others-at γ b y (others γ x us)
    by true  = others-same x us
    by false = two add-ranges (range-same a y) (others-same x us)

  collect-same : (r : Nat) (us js : List (Item Γ)) → collectᵀ r us js ≡ collect γ r us js
  collect-same r us []          = refl
  collect-same r us (unit ∷ js) = collect-same r us js
  collect-same r us (at x ∷ js) = trans (cong (λ n → collect-atᵀ n (needs T (othersᵀ x us) (countᵀ x us) r x) (collectᵀ r us js)) (count-same x js)) (by (count γ x js))
    where
    bits-one : needs T (othersᵀ x us) (countᵀ x us) r x ≡ bits-for γ r us x
    bits-one = trans (two (λ p c → needs T p c r x) (others-same x us) (count-same x us)) (bits-same a (others γ x us) (count γ x us) r x)
    by : (n : Nat) → collect-atᵀ n (needs T (othersᵀ x us) (countᵀ x us) r x) (collectᵀ r us js) ≡ collect-at γ n (bits-for γ r us x) (collect γ r us js)
    by zero    = two all-of bits-one (collect-same r us js)
    by (suc _) = collect-same r us js

  all-bits-same : (o : Left) (us : List (Item Γ)) → bitsᵀ o us ≡ bits γ o us
  all-bits-same nothing  us = refl
  all-bits-same (just r) us = collect-same r us us

  module _ {A : Set} (R : Tree A) where

    plain-same : (t : Tree A) → plainᵀ R t ≡ plain γ ks R t
    plain-same (ret v)        = refl
    plain-same (choice i l r) = two (choice i) (plain-same l) (plain-same r)
    plain-same fail           = refl

    items-same  : (o : Left) (us : List (Item Γ)) → itemsᵀ R o us ≡ items-tree γ ks R o us
    number-same : (o : Left) (n : Natᴸ) (us : List (Item Γ)) → numberᵀ R o n us ≡ number-tree γ ks R o n us
    items-same (just zero)    [] = plain-same R
    items-same (just (suc _)) [] = refl
    items-same nothing        [] = refl
    items-same o (unit ∷ us) = items-same (less-one o) us
    items-same o (at x ∷ us) = two under (trans (cong announceᵀ (all-bits-same o (at x ∷ us))) (announce-same (bits γ o (at x ∷ us)))) (number-same o (valueᴸ x γ) us)
    number-same o zeroᴸ           us = items-same o us
    number-same o (sucᴸ n)        us = number-same (less-one o) n us
    number-same o (choiceᴺ i l r) us = two (choice i) (number-same o l us) (number-same o r us)
    number-same o failᴺ           us = refl

------------------------------------------------------------------------
-- 3. The same settled outcome, for every hinted tree

module _ {γ : Envᴸ Γ} {ks : List ID} {T : Tools Γ ks} (a : Agrees γ ks T) (k : Nat) {A : Set} where

  open Walk T k {A}

  private
    n = size ks
    settled : Report n A → Outcome A
    settled = finish n (key ks) k

    status-swap : (p q r s : Status) → both (both p q) (both r s) ≡ both (both p r) (both q s)
    status-swap exhausted exhausted r         s = refl
    status-swap exhausted cut       exhausted s = refl
    status-swap exhausted cut       cut       s = refl
    status-swap cut       q         r         s = refl

    status-assoc : (p q r : Status) → both p (both q r) ≡ both (both p q) r
    status-assoc exhausted q r = refl
    status-assoc cut       q r = refl

    settle-++ : (us ws : List (Skip n A)) → settle n (key ks) k (us ++ ws) ≡ both (settle n (key ks) k us) (settle n (key ks) k ws)
    settle-++ []       ws = refl
    settle-++ (u ∷ us) ws = trans (cong (both _) (settle-++ us ws)) (status-assoc (settle-one n (key ks) k (ample n (key ks) k u) u) (settle n (key ks) k us) (settle n (key ks) k ws))

    joined-end : (x y : Result A) (P Q : Report n A) → as-outcome x ≡ settled P → as-outcome y ≡ settled Q → as-outcome (joined x y) ≡ settled (beside P Q)
    joined-end (result xs s) (result ys t) P Q e f =
      two outcome (two _++_ (cong Outcome.answers e) (cong Outcome.answers f))
        (trans (two both (cong Outcome.status e) (cong Outcome.status f))
        (trans (status-swap (walked P) (settle n (key ks) k (skipped P)) (walked Q) (settle n (key ks) k (skipped Q))) (cong (both (both (walked P) (walked Q))) (sym (settle-++ (skipped P) (skipped Q))))))

  walk-same  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → as-outcome (walk m δ s h) ≡ settled (prune n (key ks) k m δ s h)
  walkC-same : (d : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → as-outcome (walkC d m δ s i l r) ≡ settled (pruneC n (key ks) k d m δ s i l r)
  walkE-same : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → as-outcome (walkE c m δ h) ≡ settled (enterC n (key ks) k c m δ h)
  walk-same m δ s (ret v)        = refl
  walk-same m δ s (choice i l r) = walkC-same (decided i δ) m δ s i l r
  walk-same m δ s fail           = refl
  walk-same m δ s (under cs h)   = walkE-same (check n k s cs) m δ h
  walkC-same (just false) m       δ s i l r = walk-same m δ s l
  walkC-same (just true)  m       δ s i l r = walk-same m δ s r
  walkC-same nothing      zero    δ s i l r = refl
  walkC-same nothing      (suc m) δ s i l r = joined-end
    (walkE (check n k s (find-all T i false)) m ((i , false) ∷ δ) l) (walkE (check n k s (find-all T i true)) m ((i , true) ∷ δ) r)
    (enter n (key ks) k m ((i , false) ∷ δ) s (told n (key ks) k {A} i false) l) (enter n (key ks) k m ((i , true) ∷ δ) s (told n (key ks) k {A} i true) r)
    (branch false l) (branch true r)
    where
    branch : (b : Bool) (h : Hinted n A) → as-outcome (walkE (check n k s (find-all T i b)) m ((i , b) ∷ δ) h) ≡ settled (enter n (key ks) k m ((i , b) ∷ δ) s (told n (key ks) k {A} i b) h)
    branch b h = trans (cong (λ cs → as-outcome (walkE (check n k s cs) m ((i , b) ∷ δ) h)) (all-same a i b)) (walkE-same (check n k s (bindings (key ks) i b (vars n))) m ((i , b) ∷ δ) h)
  walkE-same refuted m δ h = cong (outcome []) (by (at-most (opens n (key ks) δ) m))
    where
    by : (b : Bool) → settled-by b m δ h ≡ both (settle-one n (key ks) k b (skip m δ h)) exhausted
    by true  = refl
    by false = sym (end-right _)
      where
      end-right : (p : Status) → both p exhausted ≡ p
      end-right exhausted = refl
      end-right cut       = refl
  walkE-same (open-as s) m δ h = walk-same m δ s h

-- Both together: a guard, asked with any tools that agree
module _ {γ : Envᴸ Γ} {ks : List ID} {T : Tools Γ ks} (a : Agrees γ ks T) (g : Sum Γ) (t : Nat) (p : Pairᴸ) (k m : Nat) where

  asked-same : as-outcome (Walk.begun T k m (Hints.itemsᵀ T γ (observePair p) (just t) (items g)))
             ≡ finish (size ks) (key ks) k (begin (size ks) (key ks) k m (hinted g t γ p ks))
  asked-same = trans (walk-same a k m [] (nothing-known (size ks)) (Hints.itemsᵀ T γ (observePair p) (just t) (items g)))
    (cong (λ h → finish (size ks) (key ks) k (begin (size ks) (key ks) k m h)) (items-same a (observePair p) (just t) (items g)))
