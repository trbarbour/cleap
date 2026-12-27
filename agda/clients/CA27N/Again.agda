{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27N, the scoped product of CA24N with a store of records that serve again after another
-- history. A record is made from the short history (Short), and kept with a key of it and with its
-- fuel. It serves a success whose own history passes the key, if that success has no more fuel left. The
-- pairs get the decisions of the success that they belong to. The store lives as long as one search.
module CA27N.Again where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13I.Keys using (Agree ; keys ; known)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (distinct)
open import CA24N.Reach using (kept-part)
open import CA24N.Reuse using (Notes ; its-keys-notes ; module Products ; less-fuel ; less-fuel-enough)
open import CA27N.Reads
open import CA27N.Short
open import Link.States using (sameID-true)

private variable
  A B C R X : Set

------------------------------------------------------------------------
-- What a history answers on some names, and whether another one answers the same

Answers : Set
Answers = List (ID × Maybe Bool)

answers-on : List ID → Decisions → Answers
answers-on []       ε = []
answers-on (i ∷ ks) ε = (i , decided i ε) ∷ answers-on ks ε

same : Maybe Bool → Maybe Bool → Bool
same nothing      nothing      = true
same nothing      (just _)     = false
same (just _)     nothing      = false
same (just true)  (just c)     = c
same (just false) (just true)  = false
same (just false) (just false) = true

agrees : Answers → Decisions → Bool
agrees []            ε = true
agrees ((i , m) ∷ s) ε = same m (decided i ε) && agrees s ε

private
  both-true : (c : Bool) {d : Bool} → (c && d) ≡ true → (c ≡ true) × (d ≡ true)
  both-true true  e = refl , e
  both-true false ()

  same-equal : (m k : Maybe Bool) → same m k ≡ true → m ≡ k
  same-equal nothing      nothing      e = refl
  same-equal nothing      (just _)     ()
  same-equal (just _)     nothing      ()
  same-equal (just true)  (just c)     e = cong just (sym e)
  same-equal (just false) (just true)  ()
  same-equal (just false) (just false) e = refl

  same-self : (m : Maybe Bool) → same m m ≡ true
  same-self nothing      = refl
  same-self (just true)  = refl
  same-self (just false) = refl

agrees-right : (ks : List ID) (ε₁ ε₂ : Decisions) → agrees (answers-on ks ε₁) ε₂ ≡ true → All (Alike ε₁ ε₂) ks
agrees-right []       ε₁ ε₂ e = tt
agrees-right (i ∷ ks) ε₁ ε₂ e = same-equal _ _ (fst b) , agrees-right ks ε₁ ε₂ (snd b)
  where b = both-true (same (decided i ε₁) (decided i ε₂)) e

-- Nothing more is asked than that: a history that answers alike is never turned away.
agrees-always : (ks : List ID) (ε₁ ε₂ : Decisions) → All (Alike ε₁ ε₂) ks → agrees (answers-on ks ε₁) ε₂ ≡ true
agrees-always []       ε₁ ε₂ a       = refl
agrees-always (i ∷ ks) ε₁ ε₂ (p , a) = trans (cong (λ m → same (decided i ε₁) m && agrees (answers-on ks ε₁) ε₂) (sym p))
  (trans (cong (_&& agrees (answers-on ks ε₁) ε₂) (same-self (decided i ε₁))) (agrees-always ks ε₁ ε₂ a))

------------------------------------------------------------------------
-- Three keys. Each is made of the fuel and the history that a record is made with.

record Key {B : Set} (u : Tree B) : Set₁ where
  field
    Form   : Set
    key-of : Nat → Decisions → Form
    passes : Form → Decisions → Bool
    enough : {X : Set} (f : Decisions → B → X) (n : Nat) (σ₁ σ₂ : Decisions) → passes (key-of n σ₁) σ₂ ≡ true → gather f n 0 [] σ₁ u ≡ gather f n 0 [] σ₂ u

on-names : (u : Tree B) (names : Names) → ({X : Set} (f : Decisions → B → X) → Sufficient f u names) → Key u
on-names u names enough = record
  { Form   = Answers
  ; key-of = λ n σ → answers-on (names n σ) σ
  ; passes = agrees
  ; enough = λ f n σ₁ σ₂ e → enough f n σ₁ σ₂ (agrees-right (names n σ₁) σ₁ σ₂ e) }

-- The answers on the names that were read, and on all names of the second tree
-- A list of all these names is given to each, with the proof that it has them all.
Way : Set₁
Way = {B : Set} (u : Tree B) (ks : List ID) → Notes (λ i → known i ks) u → Key u

by-reading by-all : Way
by-reading u ks all = on-names u (as-read u) (λ f → as-read-enough f u)
by-all     u ks all = on-names u (λ _ _ → ks) (all-enough u ks all)

-- The short history itself, a sorted list
same-list : Decisions → Decisions → Bool
same-list []            []            = true
same-list []            (_ ∷ _)       = false
same-list (_ ∷ _)       []            = false
same-list ((i , b) ∷ σ) ((j , c) ∷ τ) = same (just b) (just c) && (sameID i j && same-list σ τ)

same-list-equal : (σ τ : Decisions) → same-list σ τ ≡ true → σ ≡ τ
same-list-equal []            []            e = refl
same-list-equal []            (_ ∷ _)       ()
same-list-equal (_ ∷ _)       []            ()
same-list-equal ((i , b) ∷ σ) ((j , c) ∷ τ) e = put (sameID-true i j (fst e₂)) (cong bit (same-equal (just b) (just c) (fst e₁))) (same-list-equal σ τ (snd e₂))
  where
  e₁ = both-true (same (just b) (just c)) e
  e₂ = both-true (sameID i j) (snd e₁)
  bit : Maybe Bool → Bool
  bit (just b) = b
  bit nothing  = b
  put : {i j : ID} {b c : Bool} {σ τ : Decisions} → i ≡ j → b ≡ c → σ ≡ τ → (i , b) ∷ σ ≡ (j , c) ∷ τ
  put refl refl refl = refl

by-list : Way
by-list u ks all = record { Form = Decisions ; key-of = λ _ σ → σ ; passes = same-list ; enough = λ f n σ₁ σ₂ e → cong (λ σ → gather f n 0 [] σ u) (same-list-equal σ₁ σ₂ e) }

------------------------------------------------------------------------
-- The store and the walk of the first tree

record Entry (K X : Set) : Set where
  constructor entry
  field
    limit : Nat
    key   : K
    kept  : Priced X

Store : Set → Set → Set
Store K X = List (Entry K X)

-- At most `room` records, the newest ones
newest-of : {K : Set} → Nat → Store K X → Store K X
newest-of zero    s       = []
newest-of (suc c) []      = []
newest-of (suc c) (x ∷ s) = x ∷ newest-of c s

module Again {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (relevant : ID → Bool) (room : Nat) (u : Tree B) (K : Key u) where
  open Key K

  Kept : Set
  Kept = Store Form X

  look  : Nat → Decisions → Kept → Maybe (Priced X)
  lookB : Bool → Priced X → Nat → Decisions → Kept → Maybe (Priced X)
  look n σ []                 = nothing
  look n σ (entry m k r ∷ s) = lookB (less-fuel n m && passes k σ) r n σ s
  lookB true  r n σ s = just r
  lookB false r n σ s = look n σ s

  -- `σ` is the short history and `ε` the whole one. `next` gets the outcome and the store.
  at-answer : Maybe (Priced X) → Nat → (own σ : Decisions) → A → Kept → (Outcome C → Kept → R) → R
  at-answer (just r) n own σ a s next = next (select (use own a) n r) s
  at-answer nothing  n own σ a s next = shareᴸ (gather f n 0 [] σ u) λ r → next (select (use own a) n r) (newest-of room (entry n (key-of n σ) r ∷ s))

  through  : Nat → (own σ ε : Decisions) → Tree A → Kept → (Outcome C → Kept → R) → R
  throughC : Maybe Bool → Nat → (own σ ε : Decisions) → ID → Tree A → Tree A → Kept → (Outcome C → Kept → R) → R
  through n own σ ε (ret a)         s next = at-answer (look n σ s) n own σ a s next
  through n own σ ε (choice i t t′) s next = throughC (decided i ε) n own σ ε i t t′ s next
  through n own σ ε fail            s next = next (outcome [] exhausted) s
  throughC (just false) n       own σ ε i t t′ s next = through n own σ ε t s next
  throughC (just true)  n       own σ ε i t t′ s next = through n own σ ε t′ s next
  throughC nothing      zero    own σ ε i t t′ s next = next (outcome [] cut) s
  throughC nothing      (suc n) own σ ε i t t′ s next = shareᴸ (relevant i) λ c →
    through n ((i , false) ∷ own) (put-if c i false σ) ((i , false) ∷ ε) t s λ o s₁ →
    through n ((i , true) ∷ own) (put-if c i true σ) ((i , true) ∷ ε) t′ s₁ λ o′ s₂ → next (join o o′) s₂

  ----------------------------------------------------------------------
  -- It is the ordinary walk of the pair.

  -- Each record is that of some history, and is kept with the key of that one.
  Valid : Kept → Set
  Valid []                = ⊤
  Valid (entry m k r ∷ s) = (Σ Decisions λ σ₀ → (r ≡ gather f m 0 [] σ₀ u) × (k ≡ key-of m σ₀)) × Valid s

  Found : Nat → Decisions → Maybe (Priced X) → Set
  Found n σ nothing  = ⊤
  Found n σ (just r) = Σ Nat λ m → (n ≤ m) × (r ≡ gather f m 0 [] σ u)

  found : (n : Nat) (σ : Decisions) (s : Kept) → Valid s → Found n σ (look n σ s)
  found n σ []                v                    = tt
  found n σ (entry m k r ∷ s) ((σ₀ , e , q) , v) = by (less-fuel n m && passes k σ) refl
    where
    by : (c : Bool) → (less-fuel n m && passes k σ) ≡ c → Found n σ (lookB c r n σ s)
    by true  p = m , less-fuel-enough n m (fst b) , trans e (enough f m σ₀ σ (trans (cong (λ k → passes k σ) (sym q)) (snd b)))
      where b = both-true (less-fuel n m) p
    by false _ = found n σ s v

  Gives : ((Outcome C → Kept → R) → R) → Outcome C → Set
  Gives g o = Σ Kept λ s → Valid s × (∀ next → g next ≡ next o s)

  module _ (h : Worker (A × B) C) (fits : Products.Fits f use h) (all : Notes relevant u) {R : Set} where

    private
      newest-valid : (c : Nat) (s : Kept) → Valid s → Valid (newest-of c s)
      newest-valid zero    s       v       = tt
      newest-valid (suc c) []      v       = tt
      newest-valid (suc c) (x ∷ s) (e , v) = e , newest-valid c s v

      serve-right : (n m : Nat) (own σ ε : Decisions) (a : A) → n ≤ m → Agree (keys u) σ ε → select (use own a) n (gather f m 0 [] σ u) ≡ walk h n own ε (pair (ret a) u)
      serve-right n m own σ ε a p e = Products.reuse f use h fits u σ ε [] own n m a p e

    through-right  : (n : Nat) (own σ ε : Decisions) (t : Tree A) (s : Kept) → Valid s → Agree (keys u) σ ε → Gives {R} (through n own σ ε t s) (walk h n own ε (pair t u))
    through-rightC : (d : Maybe Bool) (n : Nat) (own σ ε : Decisions) (i : ID) (t t′ : Tree A) (s : Kept) → Valid s → Agree (keys u) σ ε
                   → Gives {R} (throughC d n own σ ε i t t′ s) (walkC h d n own ε i (pair t u) (pair t′ u))
    through-right n own σ ε (ret a) s v g = by (look n σ s) (found n σ s v)
      where
      by : (m : Maybe (Priced X)) → Found n σ m → Gives (at-answer m n own σ a s) (walk h n own ε (pair (ret a) u))
      by nothing  _           = _ , newest-valid room (entry n (key-of n σ) (gather f n 0 [] σ u) ∷ s) ((σ , refl , refl) , v) , λ next → cong (λ o → next o _) (serve-right n n own σ ε a (≤-refl n) g)
      by (just r) (m , p , q) = s , v , λ next → cong (λ o → next o s) (trans (cong (select (use own a) n) q) (serve-right n m own σ ε a p g))
    through-right n own σ ε (choice i t t′) s v g = through-rightC (decided i ε) n own σ ε i t t′ s v g
    through-right n own σ ε fail            s v g = s , v , λ next → refl
    through-rightC (just false) n       own σ ε i t t′ s v g = through-right n own σ ε t s v g
    through-rightC (just true)  n       own σ ε i t t′ s v g = through-right n own σ ε t′ s v g
    through-rightC nothing      zero    own σ ε i t t′ s v g = s , v , λ next → refl
    through-rightC nothing      (suc n) own σ ε i t t′ s v g =
      let s₁ , v₁ , e₁ = through-right n ((i , false) ∷ own) _ ((i , false) ∷ ε) t s v (one-more u relevant all i false g)
          s₂ , v₂ , e₂ = through-right n ((i , true) ∷ own) _ ((i , true) ∷ ε) t′ s₁ v₁ (one-more u relevant all i true g)
      in s₂ , v₂ , λ next → trans (e₁ _) (e₂ _)

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and spare fuel. `next` gets how many records there are at the end, for those who count.

module _ {A B : Set} (way : Way) (room n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  private
    count : {Y : Set} → List Y → Nat
    count []       = 0
    count (_ ∷ xs) = suc (count xs)

    -- The names of a tree, with the proof, so that they are listed once
    Listed : Set
    Listed = Σ (List ID) λ ks → Notes (λ i → known i ks) (trimmed n δ u)

    listed : Listed
    listed = distinct (trimmed n δ u) , its-keys-notes (trimmed n δ u)

  -- Only what this search can reach of the second tree is looked at.
  pairs-with : (Outcome (A × B) → Nat → R) → R
  pairs-with next = shareᴸ listed λ (ks , all) →
    Again.through (λ _ b → b) (λ _ a _ b → a , b) (λ i → known i ks) room v (way v ks all) n [] (short (λ i → known i ks) δ) δ t [] λ o s → next o (count s)
    where v = trimmed n δ u

  traces-with : (Outcome (Trace (A × B)) → Nat → R) → R
  traces-with next = shareᴸ listed λ (ks , all) →
    Again.through (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) (λ i → known i ks) room v (way v ks all) n [] (short (λ i → known i ks) δ) δ t [] λ o s → next o (count s)
    where v = trimmed n δ u

  private
    v = trimmed n δ u
    ks = fst listed
    all = snd listed
    agree = short-right v (λ i → known i ks) all δ

  -- For all trees, fuel, decisions of the caller and sizes of the store, without a premise
  again-search : pairs-with (λ o _ → o) ≡ search n δ (pair t u)
  again-search = trans (snd (snd (Again.through-right _ _ (λ i → known i ks) room v (way v ks all) values (λ _ _ _ _ _ → refl) all n [] _ δ t [] tt agree)) _)
    (trans (kept-part values n δ u t) (walk-search n [] δ (pair t u)))

  again-traced : traces-with (λ o _ → o) ≡ traced n δ (pair t u)
  again-traced = trans (snd (snd (Again.through-right _ _ (λ i → known i ks) room v (way v ks all) traces (λ _ _ _ _ _ → refl) all n [] _ δ t [] tt agree)) _)
    (trans (kept-part traces n δ u t) (walk-traced n δ (pair t u)))
