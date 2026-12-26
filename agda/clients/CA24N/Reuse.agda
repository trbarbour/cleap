{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24N, when the search of a second tree may be used again for another success of the
-- first tree. The key is what the way so far has decided on keys of the second tree. The rest of
-- the way doesn't matter, and neither does the answer. A priced record made with more fuel
-- serves less, so the fuel need not be equal. The decisions that a pair goes on with are put
-- together from the record's part and the way of the success that uses it.
module CA24N.Reuse where

open import Agda.Builtin.Nat using (_==_ ; _<_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.States using (sameID-true)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; both-extended ; known)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair)
open import CA22K.Condition using (unseen ; walk-ret)
open import CA22K.Tests using (distinct ; distinct-all)

private variable
  A B C X : Set

------------------------------------------------------------------------
-- The key

-- Which keys to note down. It has to say yes to every key of the second tree. To say yes to
-- others is right too, and then fewer successes share a record.
Notes : (ID → Bool) → Tree B → Set
Notes relevant u = (i : ID) → i occurs-in u → relevant i ≡ true

everything : ID → Bool
everything _ = true

everything-notes : (u : Tree B) → Notes everything u
everything-notes u i o = refl

its-keys : Tree B → ID → Bool
its-keys u i = known i (distinct u)

its-keys-notes : (u : Tree B) → Notes (its-keys u) u
its-keys-notes u = distinct-all u

noted-down : Bool → ID → Bool → Decisions → Decisions
noted-down true  i b rel = (i , b) ∷ rel
noted-down false i b rel = rel

private
  not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
  not-both refl ()

  lower : (n m : Nat) → suc n ≤ m → n ≤ m
  lower zero    m       p = tt
  lower (suc n) (suc m) p = lower n m p

-- What was noted down answers for the whole way, on the keys of the second tree.
note-one : (u : Tree B) (relevant : ID → Bool) → Notes relevant u → (i : ID) (b : Bool) {rel δ ε : Decisions} → Agree (keys u) (rel ++ δ) ε
         → Agree (keys u) (noted-down (relevant i) i b rel ++ δ) ((i , b) ∷ ε)
note-one u relevant all i b {rel} {δ} {ε} e = by (relevant i) refl
  where
  by : (c : Bool) → relevant i ≡ c → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)
  by true  _ = both-extended (keys u) i b e
  by false q = unseen (rel ++ δ) u i b (λ o → not-both (all i o) q) e

module Products {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) where

  -- The record for a key: a function of the fuel and the notes, and of nothing else of the way
  record-of : Decisions → Tree B → Nat → Decisions → Priced X
  record-of δ u n rel = gather f n 0 [] (rel ++ δ) u

  Fits : Set
  Fits = (m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b))

  -- The condition. `own` is the way of the success that uses the record, whoever had it made.
  reuse : Fits → (u : Tree B) (δ ε rel own : Decisions) (m n : Nat) (a : A) → m ≤ n → Agree (keys u) (rel ++ δ) ε
        → select (use own a) m (record-of δ u n rel) ≡ walk h m own ε (u >>=ᵀ λ b → ret (a , b))
  reuse fits u δ ε rel own m n a p e = trans (select-right f (use own a) (λ k o b → h k o (a , b)) own (λ k o b → fits k own o a b) u m n (rel ++ δ) ε p e)
    (walk-ret (a ,_) h m own ε u)

  ----------------------------------------------------------------------
  -- 1. A record in scope. Where the way decides a noted key, a new record begins for what lies
  -- below, with the fuel that is left there. Elsewhere the old one goes on. Nothing is compared.

  module Scoped (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where

    scoped  : Nat → Decisions → Decisions → Decisions → Priced X → Tree A → Outcome C
    scopedC : Maybe Bool → Nat → Decisions → Decisions → Decisions → Priced X → ID → Tree A → Tree A → Outcome C
    side    : Bool → Nat → ID → Bool → Decisions → Decisions → Decisions → Priced X → Tree A → Outcome C
    scoped n own rel ε r (ret a)        = select (use own a) n r
    scoped n own rel ε r (choice i t t′) = scopedC (decided i ε) n own rel ε r i t t′
    scoped n own rel ε r fail           = outcome [] exhausted
    scopedC (just false) n       own rel ε r i t t′ = scoped n own rel ε r t
    scopedC (just true)  n       own rel ε r i t t′ = scoped n own rel ε r t′
    scopedC nothing      zero    own rel ε r i t t′ = outcome [] cut
    scopedC nothing      (suc n) own rel ε r i t t′ = shareᴸ (relevant i) λ c → join (side c n i false own rel ε r t) (side c n i true own rel ε r t′)
    side true  n i b own rel ε r t = scoped n ((i , b) ∷ own) ((i , b) ∷ rel) ((i , b) ∷ ε) (record-of δ u n ((i , b) ∷ rel)) t
    side false n i b own rel ε r t = scoped n ((i , b) ∷ own) rel ((i , b) ∷ ε) r t

    module _ (fits : Fits) (all : Notes relevant u) where

      scoped-walk  : (n n₀ : Nat) (own rel ε : Decisions) (t : Tree A) → n ≤ n₀ → Agree (keys u) (rel ++ δ) ε → scoped n own rel ε (record-of δ u n₀ rel) t ≡ walk h n own ε (pair t u)
      scoped-walkC : (d : Maybe Bool) (n n₀ : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) → n ≤ n₀ → Agree (keys u) (rel ++ δ) ε
                   → scopedC d n own rel ε (record-of δ u n₀ rel) i t t′ ≡ walkC h d n own ε i (pair t u) (pair t′ u)
      side-walk    : (c : Bool) (n n₀ : Nat) (i : ID) (b : Bool) (own rel ε : Decisions) (t : Tree A) → n ≤ n₀ → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)
                   → side c n i b own rel ε (record-of δ u n₀ rel) t ≡ walk h n ((i , b) ∷ own) ((i , b) ∷ ε) (pair t u)
      scoped-walk n n₀ own rel ε (ret a)        p e = reuse fits u δ ε rel own n n₀ a p e
      scoped-walk n n₀ own rel ε (choice i t t′) p e = scoped-walkC (decided i ε) n n₀ own rel ε i t t′ p e
      scoped-walk n n₀ own rel ε fail           p e = refl
      scoped-walkC (just false) n       n₀ own rel ε i t t′ p e = scoped-walk n n₀ own rel ε t p e
      scoped-walkC (just true)  n       n₀ own rel ε i t t′ p e = scoped-walk n n₀ own rel ε t′ p e
      scoped-walkC nothing      zero    n₀ own rel ε i t t′ p e = refl
      scoped-walkC nothing      (suc n) n₀ own rel ε i t t′ p e = joined
        (side-walk (relevant i) n n₀ i false own rel ε t (lower n n₀ p) (note-one u relevant all i false {rel} {δ} e))
        (side-walk (relevant i) n n₀ i true own rel ε t′ (lower n n₀ p) (note-one u relevant all i true {rel} {δ} e))
      side-walk true  n n₀ i b own rel ε t p e = scoped-walk n n ((i , b) ∷ own) ((i , b) ∷ rel) ((i , b) ∷ ε) t (≤-refl n) e
      side-walk false n n₀ i b own rel ε t p e = scoped-walk n n₀ ((i , b) ∷ own) rel ((i , b) ∷ ε) t p e

  by-scope : (ID → Bool) → Nat → Decisions → Tree A → Tree B → Outcome C
  by-scope relevant n δ t u = Scoped.scoped relevant δ u n [] [] δ (record-of δ u n []) t

  by-scope-right : Fits → (relevant : ID → Bool) (t : Tree A) (u : Tree B) → Notes relevant u → (n : Nat) (δ : Decisions) → by-scope relevant n δ t u ≡ walk h n [] δ (pair t u)
  by-scope-right fits relevant t u all n δ = Scoped.scoped-walk relevant δ u fits all n n [] [] δ t (≤-refl n) (agree-refl (keys u) δ)

  ----------------------------------------------------------------------
  -- 2. Records in a store. Every success looks for its key.

  record Entry : Set where
    constructor entry
    field
      limit : Nat
      notes : Decisions
      kept  : Priced X
  open Entry

  Store : Set
  Store = List Entry

  -- May a record made with the second number serve the first one?
  Enough : (Nat → Nat → Bool) → Set
  Enough serves = (m n : Nat) → serves m n ≡ true → m ≤ n

  shorter : Nat → Store → Store
  shorter zero    s       = []
  shorter (suc c) []      = []
  shorter (suc c) (x ∷ s) = x ∷ shorter c s

  same-bit : Bool → Bool → Bool
  same-bit true  c     = c
  same-bit false true  = false
  same-bit false false = true

  same-notes : Decisions → Decisions → Bool
  same-notes []            []            = true
  same-notes []            (_ ∷ _)       = false
  same-notes (_ ∷ _)       []            = false
  same-notes ((i , b) ∷ δ) ((j , c) ∷ ε) = same-bit b c && (sameID i j && same-notes δ ε)

  module Stored (relevant : ID → Bool) (serves : Nat → Nat → Bool) (room : Nat) (δ : Decisions) (u : Tree B) where

    look : Nat → Decisions → Store → Maybe (Priced X)
    lookB : Bool → Priced X → Nat → Decisions → Store → Maybe (Priced X)
    look n rel []                  = nothing
    look n rel (entry m rel′ r ∷ s) = lookB (serves n m && same-notes rel rel′) r n rel s
    lookB true  r n rel s = just r
    lookB false r n rel s = look n rel s

    module _ {R : Set} where

      -- `next` gets the outcome and the store.
      at-answer : Maybe (Priced X) → Nat → Decisions → Decisions → A → Store → (Outcome C → Store → R) → R
      at-answer (just r) n own rel a s next = next (select (use own a) n r) s
      at-answer nothing  n own rel a s next = shareᴸ (record-of δ u n rel) λ r → next (select (use own a) n r) (shorter room (entry n rel r ∷ s))

      stored  : Nat → Decisions → Decisions → Decisions → Tree A → Store → (Outcome C → Store → R) → R
      storedC : Maybe Bool → Nat → Decisions → Decisions → Decisions → ID → Tree A → Tree A → Store → (Outcome C → Store → R) → R
      stored n own rel ε (ret a)        s next = at-answer (look n rel s) n own rel a s next
      stored n own rel ε (choice i t t′) s next = storedC (decided i ε) n own rel ε i t t′ s next
      stored n own rel ε fail           s next = next (outcome [] exhausted) s
      storedC (just false) n       own rel ε i t t′ s next = stored n own rel ε t s next
      storedC (just true)  n       own rel ε i t t′ s next = stored n own rel ε t′ s next
      storedC nothing      zero    own rel ε i t t′ s next = next (outcome [] cut) s
      storedC nothing      (suc n) own rel ε i t t′ s next = shareᴸ (relevant i) λ c →
        stored n ((i , false) ∷ own) (noted-down c i false rel) ((i , false) ∷ ε) t s λ o s₁ →
        stored n ((i , true) ∷ own) (noted-down c i true rel) ((i , true) ∷ ε) t′ s₁ λ o′ s₂ → next (join o o′) s₂

    -- Every record is that of its key.
    Valid : Store → Set
    Valid []                  = ⊤
    Valid (entry m rel r ∷ s) = (r ≡ record-of δ u m rel) × Valid s

    module _ (fits : Fits) (all : Notes relevant u) (enough : Enough serves) {R : Set} where

      private
        shorter-valid : (c : Nat) (s : Store) → Valid s → Valid (shorter c s)
        shorter-valid zero    s       v       = tt
        shorter-valid (suc c) []      v       = tt
        shorter-valid (suc c) (x ∷ s) (e , v) = e , shorter-valid c s v

        both-true : (c : Bool) {d : Bool} → (c && d) ≡ true → (c ≡ true) × (d ≡ true)
        both-true true  e = refl , e
        both-true false ()

        bits : (b c : Bool) → same-bit b c ≡ true → b ≡ c
        bits true  c     e = sym e
        bits false true  ()
        bits false false e = refl

        notes-equal : (δ ε : Decisions) → same-notes δ ε ≡ true → δ ≡ ε
        notes-equal []            []            e = refl
        notes-equal []            (_ ∷ _)       ()
        notes-equal (_ ∷ _)       []            ()
        notes-equal ((i , b) ∷ δ) ((j , c) ∷ ε) e = put (sameID-true i j (fst e₂)) (bits b c (fst e₁)) (notes-equal δ ε (snd e₂))
          where
          e₁ = both-true (same-bit b c) e
          e₂ = both-true (sameID i j) (snd e₁)
          put : {i j : ID} {b c : Bool} {δ ε : Decisions} → i ≡ j → b ≡ c → δ ≡ ε → (i , b) ∷ δ ≡ (j , c) ∷ ε
          put refl refl refl = refl

        Found : Nat → Decisions → Maybe (Priced X) → Set
        Found n rel nothing  = ⊤
        Found n rel (just r) = Σ Nat λ m → (n ≤ m) × (r ≡ record-of δ u m rel)

        found : (n : Nat) (rel : Decisions) (s : Store) → Valid s → Found n rel (look n rel s)
        found n rel []                   v       = tt
        found n rel (entry m rel′ r ∷ s) (e , v) = by (serves n m && same-notes rel rel′) refl
          where
          by : (c : Bool) → (serves n m && same-notes rel rel′) ≡ c → Found n rel (lookB c r n rel s)
          by true  q = m , enough n m (fst (both-true (serves n m) q)) , trans e (cong (record-of δ u m) (sym (notes-equal rel rel′ (snd (both-true (serves n m) q)))))
          by false _ = found n rel s v

        -- What the walk hands on, whoever comes next
        Gives : ((Outcome C → Store → R) → R) → Outcome C → Set
        Gives g o = Σ Store λ s → Valid s × ((next : Outcome C → Store → R) → g next ≡ next o s)

      stored-walk  : (n : Nat) (own rel ε : Decisions) (t : Tree A) (s : Store) → Valid s → Agree (keys u) (rel ++ δ) ε → Gives (stored n own rel ε t s) (walk h n own ε (pair t u))
      stored-walkC : (d : Maybe Bool) (n : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) (s : Store) → Valid s → Agree (keys u) (rel ++ δ) ε
                   → Gives (storedC d n own rel ε i t t′ s) (walkC h d n own ε i (pair t u) (pair t′ u))
      stored-walk n own rel ε (ret a)        s v e = by (look n rel s) (found n rel s v)
        where
        by : (m : Maybe (Priced X)) → Found n rel m → Gives (at-answer m n own rel a s) (walk h n own ε (pair (ret a) u))
        by nothing  _           = shorter room (entry n rel (record-of δ u n rel) ∷ s) , shorter-valid room _ (refl , v) , λ next → cong (λ o → next o _) (reuse fits u δ ε rel own n n a (≤-refl n) e)
        by (just r) (m , p , q) = s , v , λ next → cong (λ o → next o s) (trans (cong (select (use own a) n) q) (reuse fits u δ ε rel own n m a p e))
      stored-walk n own rel ε (choice i t t′) s v e = stored-walkC (decided i ε) n own rel ε i t t′ s v e
      stored-walk n own rel ε fail           s v e = s , v , λ next → refl
      stored-walkC (just false) n       own rel ε i t t′ s v e = stored-walk n own rel ε t s v e
      stored-walkC (just true)  n       own rel ε i t t′ s v e = stored-walk n own rel ε t′ s v e
      stored-walkC nothing      zero    own rel ε i t t′ s v e = s , v , λ next → refl
      stored-walkC nothing      (suc n) own rel ε i t t′ s v e = then′ (stored-walk n ((i , false) ∷ own) (noted-down (relevant i) i false rel) ((i , false) ∷ ε) t s v (note-one u relevant all i false {rel} {δ} e))
        where
        L = walk h n ((i , false) ∷ own) ((i , false) ∷ ε) (pair t u)
        N = walk h n ((i , true) ∷ own) ((i , true) ∷ ε) (pair t′ u)
        then′ : Gives (stored n ((i , false) ∷ own) (noted-down (relevant i) i false rel) ((i , false) ∷ ε) t s) L → Gives (storedC nothing (suc n) own rel ε i t t′ s) (join L N)
        then′ (s₁ , v₁ , e₁) = last (stored-walk n ((i , true) ∷ own) (noted-down (relevant i) i true rel) ((i , true) ∷ ε) t′ s₁ v₁ (note-one u relevant all i true {rel} {δ} e))
          where
          last : Gives (stored n ((i , true) ∷ own) (noted-down (relevant i) i true rel) ((i , true) ∷ ε) t′ s₁) N → Gives (storedC nothing (suc n) own rel ε i t t′ s) (join L N)
          last (s₂ , v₂ , e₂) = s₂ , v₂ , λ next → trans (e₁ _) (e₂ (λ o′ s₃ → next (join L o′) s₃))

  by-store : (ID → Bool) → (Nat → Nat → Bool) → Nat → Nat → Decisions → Tree A → Tree B → {R : Set} → (Outcome C → Store → R) → R
  by-store relevant serves room n δ t u = Stored.stored relevant serves room δ u n [] [] δ t []

  by-store-right : Fits → (relevant : ID → Bool) (serves : Nat → Nat → Bool) (room : Nat) (t : Tree A) (u : Tree B) → Notes relevant u → Enough serves
                 → (n : Nat) (δ : Decisions) → by-store relevant serves room n δ t u (λ o _ → o) ≡ walk h n [] δ (pair t u)
  by-store-right fits relevant serves room t u all enough n δ = snd (snd (Stored.stored-walk relevant serves room δ u fits all enough n [] [] δ t [] tt (agree-refl (keys u) δ))) (λ o _ → o)

------------------------------------------------------------------------
-- When a record's fuel is enough

same-fuel less-fuel : Nat → Nat → Bool
same-fuel m n = m == n
less-fuel m n = by (n < m)
  where
  by : Bool → Bool
  by true  = false
  by false = true

same-fuel-enough : (m n : Nat) → same-fuel m n ≡ true → m ≤ n
same-fuel-enough zero    n       e = tt
same-fuel-enough (suc m) zero    ()
same-fuel-enough (suc m) (suc n) e = same-fuel-enough m n e

less-fuel-enough : (m n : Nat) → less-fuel m n ≡ true → m ≤ n
less-fuel-enough zero    n       e = tt
less-fuel-enough (suc m) zero    ()
less-fuel-enough (suc m) (suc n) e = less-fuel-enough m n e

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and spare fuel. The state of a pair is the record's part
-- before the way of the success that is served.

module Pairs {A B : Set} = Products {A} {B} (λ _ b → b) (λ _ a _ b → a , b) values
module Traces {A B : Set} = Products {A} {B} (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

module _ (relevant : ID → Bool) (t : Tree A) (u : Tree B) (all : Notes relevant u) (n : Nat) (δ : Decisions) where

  scoped-pairs : Pairs.by-scope relevant n δ t u ≡ search n δ (pair t u)
  scoped-pairs = trans (Pairs.by-scope-right (λ _ _ _ _ _ → refl) relevant t u all n δ) (walk-search n [] δ (pair t u))

  scoped-traces : Traces.by-scope relevant n δ t u ≡ traced n δ (pair t u)
  scoped-traces = trans (Traces.by-scope-right (λ _ _ _ _ _ → refl) relevant t u all n δ) (walk-traced n δ (pair t u))

  module _ (serves : Nat → Nat → Bool) (enough : (m n : Nat) → serves m n ≡ true → m ≤ n) (room : Nat) where

    stored-pairs : Pairs.by-store relevant serves room n δ t u (λ o _ → o) ≡ search n δ (pair t u)
    stored-pairs = trans (Pairs.by-store-right (λ _ _ _ _ _ → refl) relevant serves room t u all enough n δ) (walk-search n [] δ (pair t u))

    stored-traces : Traces.by-store relevant serves room n δ t u (λ o _ → o) ≡ traced n δ (pair t u)
    stored-traces = trans (Traces.by-store-right (λ _ _ _ _ _ → refl) relevant serves room t u all enough n δ) (walk-traced n δ (pair t u))
