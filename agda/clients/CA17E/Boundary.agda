{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17E: what a reading of k places shows, for ANY stream. The end is seen exactly if there are fewer than k answers.
-- With exactly k the reader has them all and can't know it. No search and no source program is spoken of here.
module CA17E.Boundary where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Outcome using (Outcome; outcome; answers; status; Status)
open import Kics.Runtime using (_≤_)
open import CA10D.Workloads using (length)
open import CA10E.Budgets using (index)
open import CA13A.Agreement using (foldˡ; encode)
open import CA13A.Stream hiding (more)
open import CA17E.Reader

private variable
  A B : Set
  v   : A

------------------------------------------------------------------------
-- The reader gives what `take` gives, folded

read-is : (k : Nat) (f : B → A → B) (b : B) (s : Stream A) → read k f b s ≡ (foldˡ f b (front (take k s)) , ended (take k s))
read-is zero    f b s           = refl
read-is (suc k) f b (yield v s) = read-is k f (f b v) s
read-is (suc k) f b (done p)    = refl

private
  nothing-more : (xs : List A) → xs ++ [] ≡ xs
  nothing-more []       = refl
  nothing-more (x ∷ xs) = cong (x ∷_) (nothing-more xs)

  one-more : (xs : List A) (v : A) (ys : List A) → (xs ++ v ∷ []) ++ ys ≡ xs ++ v ∷ ys
  one-more []       v ys = refl
  one-more (x ∷ xs) v ys = cong (x ∷_) (one-more xs v ys)

-- A property of what was read so far, together with the answers read, that each step keeps, holds at the stop. So a client
-- can prove something of its own summary without naming a list in the program.
read-keeps : (P : List A → B → Set) (f : B → A → B) → ((vs : List A) (b : B) (v : A) → P vs b → P (vs ++ v ∷ []) (f b v))
           → (k : Nat) (vs : List A) (b : B) (s : Stream A) → P vs b → P (vs ++ front (take k s)) (fst (read k f b s))
read-keeps P f step zero    vs b s           h = subst (λ xs → P xs b) (sym (nothing-more vs)) h
read-keeps P f step (suc k) vs b (done p)    h = subst (λ xs → P xs b) (sym (nothing-more vs)) h
read-keeps P f step (suc k) vs b (yield v s) h =
  subst (λ xs → P xs (fst (read k f (f b v) s))) (one-more vs v (front (take k s))) (read-keeps P f step k (vs ++ v ∷ []) (f b v) s (step vs b v h))

------------------------------------------------------------------------
-- When the end is seen

size : Stream A → Nat
size (yield _ s) = suc (size s)
size (done _)    = zero

-- One place more than there are answers shows the end,
seen : (k : Nat) (s : Stream A) → suc (size s) ≤ k → ended (take k s) ≡ just (final s)
seen (suc k) (yield v s) h = seen k s h
seen (suc k) (done p)    h = refl

-- and nothing less does.
unseen : (k : Nat) (s : Stream A) → k ≤ size s → ended (take k s) ≡ nothing
unseen zero    s           h = refl
unseen (suc k) (yield v s) h = unseen k s h

only-seen : (k : Nat) (s : Stream A) (q : Status) → ended (take k s) ≡ just q → (suc (size s) ≤ k) × (final s ≡ q)
only-seen (suc k) (yield v s) q e = only-seen k s q e
only-seen (suc k) (done p)    q e = tt , cong (λ { (just c) → c ; nothing → p }) e

-- Without a status all k places were used.
full : (k : Nat) (s : Stream A) → ended (take k s) ≡ nothing → length (front (take k s)) ≡ k
full zero    s           e = refl
full (suc k) (yield v s) e = cong suc (full k s e)
full (suc k) (done p)    e = ⊥-elim (subst (λ { (just _) → ⊤ ; nothing → ⊥ }) e tt)

-- THE BOUNDARY: with exactly as many places as answers the reader has them all, and no status.
have-all : (k : Nat) (s : Stream A) → size s ≤ k → front (take k s) ≡ answers (decode s)
have-all zero    (done p)    h = refl
have-all (suc k) (yield v s) h = cong (v ∷_) (have-all k s h)
have-all (suc k) (done p)    h = refl

≤-self : (n : Nat) → n ≤ n
≤-self zero    = tt
≤-self (suc n) = ≤-self n

exactly : (s : Stream A) → take (size s) s ≡ taken (answers (decode s)) nothing
exactly (yield v s) = cong (λ t → taken (v ∷ front t) (ended t)) (exactly s)
exactly (done p)    = refl

-- It isn't a weakness of this reader. Two streams that differ in their end alone give the same reading up to there.
can't-know : (k : Nat) (f : B → A → B) (b : B) (vs : List A) (p q : Status) → k ≤ length vs → read k f b (encode vs p) ≡ read k f b (encode vs q)
can't-know zero    f b vs       p q h = refl
can't-know (suc k) f b (v ∷ vs) p q h = can't-know k f (f b v) vs p q h

------------------------------------------------------------------------
-- Positions: a partial reading is a part of the whole, at the same numbers

place : (k : Nat) (s : Stream A) → v ∈ front (take k s) → v ∈ answers (decode s)
place (suc k) (yield w s) (inl e) = inl e
place (suc k) (yield w s) (inr m) = inr (place k s m)

place-index : (k : Nat) (s : Stream A) (m : v ∈ front (take k s)) → index (answers (decode s)) (place k s m) ≡ index (front (take k s)) m
place-index (suc k) (yield w s) (inl e) = refl
place-index (suc k) (yield w s) (inr m) = cong suc (place-index k s m)

-- What comes at a number below k was read. `there` takes back what `place` does.
there : (k : Nat) (s : Stream A) (x : v ∈ answers (decode s)) → suc (index (answers (decode s)) x) ≤ k → v ∈ front (take k s)
there (suc k) (yield w s) (inl e) h = inl e
there (suc k) (yield w s) (inr x) h = inr (there k s x h)

place-there : (k : Nat) (s : Stream A) (x : v ∈ answers (decode s)) (h : suc (index (answers (decode s)) x) ≤ k) → place k s (there k s x h) ≡ x
place-there (suc k) (yield w s) (inl e) h = refl
place-there (suc k) (yield w s) (inr x) h = cong inr (place-there k s x h)

there-any : (k : Nat) (s : Stream A) (x : v ∈ answers (decode s)) (h : suc (index (answers (decode s)) x) ≤ k) (m : v ∈ front (take k s))
          → place k s m ≡ x → m ≡ there k s x h
there-any (suc k) (yield w s) (inl e) h (inl e′) p = cong inl (left p)
  where
  left : {X Y : Set} {a b : X} → _≡_ {A = X ⊎ Y} (inl a) (inl b) → a ≡ b
  left {a = a} p = cong (λ { (inl c) → c ; (inr _) → a }) p
there-any (suc k) (yield w s) (inl e) h (inr m)  p = ⊥-elim (subst (λ { (inl _) → ⊥ ; (inr _) → ⊤ }) p tt)
there-any (suc k) (yield w s) (inr x) h (inl e)  p = ⊥-elim (subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) p tt)
there-any (suc k) (yield w s) (inr x) h (inr m)  p = cong inr (there-any k s x h m (right p))
  where
  right : {X Y : Set} {a b : Y} → _≡_ {A = X ⊎ Y} (inr a) (inr b) → a ≡ b
  right {a = a} p = cong (λ { (inr c) → c ; (inl _) → a }) p

in-range : (k : Nat) (s : Stream A) (m : v ∈ front (take k s)) → suc (index (answers (decode s)) (place k s m)) ≤ k
in-range (suc k) (yield w s) (inl e) = tt
in-range (suc k) (yield w s) (inr m) = in-range k s m

-- Two places of a partial reading stay two.
place-once : (k : Nat) (s : Stream A) (m m′ : v ∈ front (take k s)) → place k s m ≡ place k s m′ → m ≡ m′
place-once k s m m′ p = trans (there-any k s (place k s m′) (in-range k s m′) m p) (sym (there-any k s (place k s m′) (in-range k s m′) m′ refl))

-- If the end was seen, each place of the whole was read.
reached : (k : Nat) (s : Stream A) → suc (size s) ≤ k → (x : v ∈ answers (decode s)) → suc (index (answers (decode s)) x) ≤ k
reached (suc k) (yield w s) h (inl e) = tt
reached (suc k) (yield w s) h (inr x) = reached k s h x
