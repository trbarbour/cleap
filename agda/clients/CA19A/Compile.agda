{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19A, keys as conditions. A word of keys and the earlier decisions become guards of
-- CA14C's language, between positions: a position whose key came before equals the first
-- position of that key, and the first position of a decided key equals the decided bit.
module CA19A.Compile where

open import Kics.Base
open import Kics.Bag using (_≅_; iso; sym; trans; cong; subst; unique)
open import Kics.Runtime using (ID; Decisions; sameID; decided)
open import CA13H.Language using (_⇔_)
open import CA14C.Program
open import CA14C.Paths using (Fits; FitsC; Sat-unique; reflect)
open import CA14C.Project using (size)
open import CA18D.Word using (Consistent; consistent; open-keys; open-keysC; length; need; shut; known; sameID-sound)
open import CA18D.Paths using (fits→; fits←; Consistent-unique; consistent≅)

------------------------------------------------------------------------
-- 1. The translation. `E` says what a key stands for: nothing yet, a bit that was decided
-- before the word, or the first position that has the key.

Meaning : Nat → Set
Meaning n = ID → Maybe (Term n)

pick : {A : Set} → Bool → A → Maybe A → Maybe A
pick true  a m = just a
pick false a m = m

_↦_,,_ : {n : Nat} → ID → Term n → Meaning n → Meaning n
(i ↦ t ,, E) j = pick (sameID j i) t (E j)

-- `n` positions in all. The word is what is left of it, and `at` says where that stands.
link  : (n m : Nat) → (Var m → Var n) → Meaning n → Keys m → Guards n
linkC : {n : Nat} → Maybe (Term n) → (m : Nat) → (Var (suc m) → Var n) → Meaning n → ID → Keys m → Guards n
link n zero    at E _        = []
link n (suc m) at E (i , is) = linkC (E i) m at E i is
linkC nothing            m at E i is = link _ m (λ x → at (inr x)) (i ↦ var (at (inl tt)) ,, E) is
linkC (just (bit b))     m at E i is = (var (at (inl tt)) ≐ bit b) ∷ link _ m (λ x → at (inr x)) (i ↦ var (at (inl tt)) ,, E) is
linkC (just (var first)) m at E i is = (var first ≐ var (at (inl tt))) ∷ link _ m (λ x → at (inr x)) E is

constant : {n : Nat} → Maybe Bool → Maybe (Term n)
constant nothing  = nothing
constant (just b) = just (bit b)

-- The guards that a word adds
added : (n : Nat) → Decisions → Keys n → Guards n
added n δ ks = link n n (λ x → x) (λ i → constant (decided i δ)) ks

------------------------------------------------------------------------
-- 2. They say that the row keeps to the decisions, its own earlier ones included

private
  read : {n : Nat} → Bits n → Maybe (Term n) → Maybe Bool
  read ρ nothing  = nothing
  read ρ (just t) = just (value _ ρ t)

  -- Read in the row, the keys stand for what the search has decided.
  Agree : {n : Nat} → Bits n → Meaning n → Decisions → Set
  Agree ρ E δ = (j : ID) → read ρ (E j) ≡ decided j δ

  -- `σ` is the part of the row that the rest of the word speaks of.
  Part : {n m : Nat} → Bits n → (Var m → Var n) → Bits m → Set
  Part {n} {m} ρ at σ = (x : Var m) → look n ρ (at x) ≡ look m σ x

  just-same : {a b : Bool} → _≡_ {A = Maybe Bool} (just a) (just b) → a ≡ b
  just-same {a} = cong λ { (just c) → c ; nothing → a }

  drawn : {n : Nat} (ρ : Bits n) (E : Meaning n) (δ : Decisions) (i : ID) (x : Var n) (b : Bool) → look n ρ x ≡ b
        → Agree ρ E δ → Agree ρ (i ↦ var x ,, E) ((i , b) ∷ δ)
  drawn ρ E δ i x b e h j with sameID j i
  ... | true  = cong just e
  ... | false = h j

  -- The first position of a decided key stands for the decided bit from then on.
  settled : {n : Nat} (ρ : Bits n) (E : Meaning n) (δ : Decisions) (i : ID) (x : Var n) → decided i δ ≡ just (look n ρ x)
          → Agree ρ E δ → Agree ρ (i ↦ var x ,, E) δ
  settled ρ E δ i x e h j = at (sameID j i) refl
    where
    at : (s : Bool) → sameID j i ≡ s → read ρ (pick s (var x) (E j)) ≡ decided j δ
    at true  q = trans (sym e) (cong (λ k → decided k δ) (sym (sameID-sound j i q)))
    at false q = h j

link-means : (n m : Nat) (at : Var m → Var n) (E : Meaning n) (δ : Decisions) (ks : Keys m) (ρ : Bits n) (σ : Bits m)
           → Agree ρ E δ → Part ρ at σ → Sat n ρ (link n m at E ks) ⇔ Fits m δ ks σ
link-means n zero    at E δ _        ρ _       h p = (λ _ → tt) , λ _ → tt
link-means n (suc m) at E δ (i , is) ρ (b , σ) h p = go (E i) (h i) (decided i δ) refl
  where
  next = λ x → at (inr x)
  rest = λ x → p (inr x)
  here : look n ρ (at (inl tt)) ≡ b
  here = p (inl tt)

  go : (t : Maybe (Term n)) → read ρ t ≡ decided i δ → (d : Maybe Bool) → decided i δ ≡ d → Sat n ρ (linkC t m at E i is) ⇔ FitsC d m δ i is b σ
  go nothing        e nothing  u = link-means n m next _ ((i , b) ∷ δ) is ρ σ (drawn ρ E δ i _ b here h) rest
  go nothing        e (just c) u with trans e u
  ... | ()
  go (just t)       e nothing  u with trans e u
  ... | ()
  go (just (bit a)) e (just c) u = (λ { (s , r) → trans (sym (a≡c)) (trans (sym s) here) , fst (tail s) r })
                                 , λ { (q , r) → first q , snd (tail (first q)) r }
    where
    a≡c : a ≡ c
    a≡c = just-same (trans e u)
    first : c ≡ b → look n ρ (at (inl tt)) ≡ a
    first q = trans here (trans (sym q) (sym a≡c))
    tail : look n ρ (at (inl tt)) ≡ a → Sat n ρ (link n m next (i ↦ var (at (inl tt)) ,, E) is) ⇔ Fits m δ is σ
    tail s = link-means n m next _ δ is ρ σ (settled ρ E δ i _ (trans (sym e) (cong just (sym s))) h) rest
  go (just (var y)) e (just c) u = (λ { (s , r) → trans (sym y≡c) (trans s here) , fst tail r })
                                 , λ { (q , r) → trans y≡c (trans q (sym here)) , snd tail r }
    where
    y≡c : look n ρ y ≡ c
    y≡c = just-same (trans e u)
    tail = link-means n m next E δ is ρ σ h rest

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) where

  private
    begun : Agree ρ (λ i → constant (decided i δ)) δ
    begun j with decided j δ
    ... | nothing = refl
    ... | just _  = refl

    kept : Sat n ρ (added n δ ks) ⇔ Fits n δ ks ρ
    kept = link-means n n (λ x → x) _ δ ks ρ ρ begun (λ x → refl)

  -- The added guards hold exactly for the consistent rows.
  added≅consistent : Sat n ρ (added n δ ks) ≅ Consistent n δ ks ρ
  added≅consistent = iso (λ s → fits→ n δ ks ρ (fst kept s)) (λ c → snd kept (fits← n δ ks ρ c))
    (λ s → Sat-unique n ρ (added n δ ks) _ s) (λ c → Consistent-unique n δ ks ρ _ c)

  -- The same for the tests
  added-test : satisfies n (added n δ ks) ρ ≡ consistent n δ ks ρ
  added-test = bool-ext _ _
    (λ e → from (consistent≅ n δ ks ρ) (to added≅consistent (to (reflect n (added n δ ks) ρ) e)))
    (λ e → from (reflect n (added n δ ks) ρ) (from added≅consistent (to (consistent≅ n δ ks ρ) e)))
    where
    open _≅_
    bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
    bool-ext true  b     f g = sym (f refl)
    bool-ext false true  f g = g refl
    bool-ext false false f g = refl

------------------------------------------------------------------------
-- 3. How many there are. Each position costs one unit of fuel or adds one guard.

private
  stands : {n : Nat} → Maybe (Term n) → Bool
  stands nothing  = false
  stands (just _) = true

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  link-number : (n m : Nat) (at : Var m → Var n) (E : Meaning n) (s : ID → Bool) → ((j : ID) → stands (E j) ≡ s j) → (ks : Keys m)
              → size (link n m at E ks) + length (open-keys m s ks) ≡ m
  link-number n zero    at E s h _        = refl
  link-number n (suc m) at E s h (i , is) = go (E i) (s i) (h i) refl
    where
    also : (t : Term n) → (j : ID) → stands ((i ↦ t ,, E) j) ≡ (sameID j i || s j)
    also t j with sameID j i
    ... | true  = refl
    ... | false = h j
    -- A decided key was there already.
    again : (t : Term n) → s i ≡ true → (j : ID) → stands ((i ↦ t ,, E) j) ≡ s j
    again t e j = at′ (sameID j i) refl
      where
      at′ : (b : Bool) → sameID j i ≡ b → stands (pick b t (E j)) ≡ s j
      at′ true  q = trans (sym e) (cong s (sym (sameID-sound j i q)))
      at′ false q = h j
    go : (t : Maybe (Term n)) (b : Bool) → stands t ≡ b → s i ≡ b → size (linkC t m at E i is) + length (open-keysC b m s i is) ≡ suc m
    go nothing        false e u = trans (+-suc (size (link n m _ _ is)) _) (cong suc (link-number n m _ _ _ (also _) is))
    go (just (bit _)) true  e u = cong suc (link-number n m _ _ s (again _ u) is)
    go (just (var _)) true  e u = cong suc (link-number n m _ E s h is)

number : (n : Nat) (δ : Decisions) (ks : Keys n) → size (added n δ ks) + need n δ ks ≡ n
number n δ ks = link-number n n (λ x → x) _ (shut δ) begun ks
  where
  begun : (j : ID) → stands (constant {n} (decided j δ)) ≡ known (decided j δ)
  begun j with decided j δ
  ... | nothing = refl
  ... | just _  = refl
