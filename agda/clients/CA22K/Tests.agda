{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22K, two tests for trees that nothing is known of, and what is done if they say no.
-- Neither has a premise. `checked` looks at the keys of both trees once, before the search.
-- `guarded` looks at what each success of the first tree has decided, and searches again for
-- that success alone. A way that fails is never asked about. Both look only at the parts of the
-- trees that the limit lets a search reach.
module CA22K.Tests where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; ∈-++⁺)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.States using (sameID-true)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; known ; insert ; insertB ; merge)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair ; product ; known-key)
open import CA22K.Condition

private variable
  A B C X : Set

key-of : (t : Tree A) (i : ID) → i occurs-in t → i ∈ keys t
key-of (choice j l r) i (inl e)       = inl (sym e)
key-of (choice j l r) i (inr (inl o)) = inr (∈-++⁺ (keys l) (inl (key-of l i o)))
key-of (choice j l r) i (inr (inr o)) = inr (∈-++⁺ (keys l) (inr (key-of r i o)))

private
  not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
  not-both refl ()

  open-or-not : {d : Maybe Bool} {b : Bool} → d ≡ just b → d ≡ nothing → ⊥
  open-or-not refl ()

------------------------------------------------------------------------
-- The test before the search: a key of the first tree is decided, or the second hasn't got it.

none-open : Decisions → List ID → List ID → Bool
none-open δ []       ks = true
none-open δ (i ∷ is) ks = by (decided i δ)
  module None-open where
  past : Bool → Bool
  past true  = false
  past false = none-open δ is ks
  by : Maybe Bool → Bool
  by (just _) = none-open δ is ks
  by nothing  = past (known i ks)

settled : Decisions → Tree A → Tree B → Bool
settled δ t u = none-open δ (keys t) (keys u)

settled-sound : (δ : Decisions) (t : Tree A) (u : Tree B) → settled δ t u ≡ true → Settled δ t u
settled-sound δ t u e i o o′ = none (keys t) e (key-of t i o)
  where
  ks = keys u
  none : (is : List ID) → none-open δ is ks ≡ true → i ∈ is → decided i δ ≡ nothing → ⊥
  none []       e () q
  none (k ∷ is) e m q = go (decided k δ) refl e m
    where
    ask : (c : Bool) → known k ks ≡ c → None-open.past δ k is ks c ≡ true → i ∈ (k ∷ is) → ⊥
    ask true  p () m
    ask false p e (inl r) = not-both (known-key k ks (subst (_∈ ks) (sym r) (key-of u i o′))) p
    ask false p e (inr m) = none is e m q
    go : (d : Maybe Bool) → decided k δ ≡ d → None-open.by δ k is ks d ≡ true → i ∈ (k ∷ is) → ⊥
    go (just b) p e (inl r) = open-or-not (trans (cong (λ j → decided j δ) (sym r)) p) q
    go (just b) p e (inr m) = none is e m q
    go nothing  p e m       = ask (known k ks) refl e m

------------------------------------------------------------------------
-- The test at a success: no decision of its way is on a key of the second tree.

clear : Decisions → List ID → Bool
clear []              ks = true
clear ((i , _) ∷ own) ks = by (known i ks)
  module Clear where
  by : Bool → Bool
  by true  = false
  by false = clear own ks

clear-sound : (δ own : Decisions) (u : Tree B) (ks : List ID) → ((i : ID) → i occurs-in u → known i ks ≡ true) → clear own ks ≡ true → Agree (keys u) δ (own ++ δ)
clear-sound δ []              u ks all e = agree-refl (keys u) δ
clear-sound δ ((i , b) ∷ own) u ks all e = go (known i ks) refl e
  where
  go : (c : Bool) → known i ks ≡ c → Clear.by i b own ks c ≡ true → Agree (keys u) δ ((i , b) ∷ (own ++ δ))
  go true  p ()
  go false p e = unseen δ u i b (λ o → not-both (all i o) p) (clear-sound δ own u ks all e)

-- The keys of a tree, each once. A generated tree has the same key in many places, and every
-- success would be compared with all of them.
distinct : Tree A → List ID
distinct u = merge (keys u) []

private
  known-insert : (i k : ID) (ks : List ID) → known i (insert k ks) ≡ known i (k ∷ ks)
  known-insert i k ks = go (known k ks) refl
    where
    there : (c : Bool) → sameID i k ≡ c → known k ks ≡ true → known i ks ≡ (c || known i ks)
    there true  e q = subst (λ j → known j ks ≡ true) (sym (sameID-true i k e)) q
    there false e q = refl
    go : (c : Bool) → known k ks ≡ c → known i (insertB c k ks) ≡ known i (k ∷ ks)
    go true  q = there (sameID i k) refl q
    go false q = refl

  known-merge : (i : ID) (ks : List ID) → known i (merge ks []) ≡ known i ks
  known-merge i []       = refl
  known-merge i (k ∷ ks) = trans (known-insert i k (merge ks [])) (cong (sameID i k ||_) (known-merge i ks))

distinct-all : (u : Tree A) (i : ID) → i occurs-in u → known i (distinct u) ≡ true
distinct-all u i o = trans (known-merge i (keys u)) (known-key i (keys u) (key-of u i o))

------------------------------------------------------------------------
-- The two products, for the same observers as CA20L's

module Run {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) where

  checked : Nat → Decisions → Tree A → Tree B → Outcome C
  checked n δ t u = shareᴸ (trimmed n δ u) λ v → by v (settled δ (trimmed n δ t) v)
    module Checked where
    by : Tree B → Bool → Outcome C
    by v true  = product f use n δ t v
    by v false = walk h n [] δ (pair t u)

  -- The search of the second tree for one success of the first
  alone : Decisions → Tree B → Worker A C
  alone δ u m own a = walk (λ k o b → h k o (a , b)) m own (own ++ δ) u

  serve : Decisions → Tree B → Priced X → List ID → Worker A C
  serve δ u r ks m own a = by (clear own ks)
    module Serve where
    by : Bool → Outcome C
    by true  = select (use own a) m r
    by false = alone δ u m own a

  guarded : Nat → Decisions → Tree A → Tree B → Outcome C
  guarded n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (gather f n 0 [] δ v) λ r → shareᴸ (distinct v) λ ks → walk (serve δ u r ks) n [] δ t

  module _ (fits : (m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b))) where

    checked-right : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → checked n δ t u ≡ walk h n [] δ (pair t u)
    checked-right t u n δ = go (settled δ (trimmed n δ t) v) refl
      where
      v = trimmed n δ u
      go : (c : Bool) → settled δ (trimmed n δ t) v ≡ c → Checked.by n δ t u v c ≡ walk h n [] δ (pair t u)
      go true  e = reachable-right f use h fits t u n δ (trimmed-harmless n δ t v (settled-harmless δ n (trimmed n δ t) v (settled-sound δ (trimmed n δ t) v e)))
      go false e = refl

    guarded-right : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → guarded n δ t u ≡ walk h n [] δ (pair t u)
    guarded-right t u n δ = along n [] t (≤-refl n)
      where
      v  = trimmed n δ u
      R  = gather f n 0 [] δ v
      ks = distinct v
      fair : (m : Nat) (own : Decisions) (a : A) → m ≤ n → serve δ u R ks m own a ≡ alone δ u m own a
      fair m own a p = go (clear own ks) refl
        where
        go : (c : Bool) → clear own ks ≡ c → Serve.by δ u R ks m own a c ≡ alone δ u m own a
        go true  e = trans (select-right f (use own a) (λ k o b → h k o (a , b)) own (λ k o b → fits k own o a b) v m n δ (own ++ δ) p kept)
          (trimmed-walk (λ k o b → h k o (a , b)) u n m own δ (own ++ δ) p kept)
          where
          kept = clear-sound δ own v ks (distinct-all v) e
        go false e = refl
      lower : (k m : Nat) → suc k ≤ m → k ≤ m
      lower zero    m       p = tt
      lower (suc k) (suc m) p = lower k m p
      along  : (m : Nat) (own : Decisions) (t : Tree A) → m ≤ n → walk (serve δ u R ks) m own (own ++ δ) t ≡ walk h m own (own ++ δ) (pair t u)
      alongC : (d : Maybe Bool) (m : Nat) (own : Decisions) (i : ID) (t t′ : Tree A) → m ≤ n → walkC (serve δ u R ks) d m own (own ++ δ) i t t′ ≡ walkC h d m own (own ++ δ) i (pair t u) (pair t′ u)
      along m own (ret a)         p = trans (fair m own a p) (walk-ret (a ,_) h m own (own ++ δ) u)
      along m own (choice i t t′) p = alongC (decided i (own ++ δ)) m own i t t′ p
      along m own fail            p = refl
      alongC (just false) m       own i t t′ p = along m own t p
      alongC (just true)  m       own i t t′ p = along m own t′ p
      alongC nothing      zero    own i t t′ p = refl
      alongC nothing      (suc m) own i t t′ p = joined (along m ((i , false) ∷ own) t (lower m n p)) (along m ((i , true) ∷ own) t′ (lower m n p))

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and spare fuel

module Pairs {A B : Set} = Run {A} {B} (λ _ b → b) (λ _ a _ b → a , b) values
module Traces {A B : Set} = Run {A} {B} (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

checked-pairs guarded-pairs : Nat → Decisions → Tree A → Tree B → Outcome (A × B)
checked-pairs = Pairs.checked
guarded-pairs = Pairs.guarded

checked-traces guarded-traces : Nat → Decisions → Tree A → Tree B → Outcome (Trace (A × B))
checked-traces = Traces.checked
guarded-traces = Traces.guarded

module _ (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

  checked-search : checked-pairs n δ t u ≡ search n δ (pair t u)
  checked-search = trans (Pairs.checked-right (λ _ _ _ _ _ → refl) t u n δ) (walk-search n [] δ (pair t u))

  guarded-search : guarded-pairs n δ t u ≡ search n δ (pair t u)
  guarded-search = trans (Pairs.guarded-right (λ _ _ _ _ _ → refl) t u n δ) (walk-search n [] δ (pair t u))

  checked-traced : checked-traces n δ t u ≡ traced n δ (pair t u)
  checked-traced = trans (Traces.checked-right (λ _ _ _ _ _ → refl) t u n δ) (walk-traced n δ (pair t u))

  guarded-traced : guarded-traces n δ t u ≡ traced n δ (pair t u)
  guarded-traced = trans (Traces.guarded-right (λ _ _ _ _ _ → refl) t u n δ) (walk-traced n δ (pair t u))
