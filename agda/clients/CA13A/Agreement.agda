{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A, the proofs. Decoding the stream gives the outcome of `search`: the same answers in the same order and
-- the same status, for every finite tree, every decision state and every fuel, so also after a cut.
module CA13A.Agreement where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; _≅_)
open import Kics.Runtime
open import CA10C.Postponed using (postponed; same-search)
open import CA13A.Strict
open import CA13A.Stream

private
  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl

------------------------------------------------------------------------
-- The frozen reference is today's runtime

strict-same  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → strict n δ t ≡ search n δ t
strict-sameC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → strictC m n δ i l r ≡ searchC m n δ i l r
strict-same n δ (ret v)        = refl
strict-same n δ (choice i l r) = strict-sameC (decided i δ) n δ i l r
strict-same n δ fail           = refl
strict-sameC (just false) n       δ i l r = strict-same n δ l
strict-sameC (just true)  n       δ i l r = strict-same n δ r
strict-sameC nothing      zero    δ i l r = refl
strict-sameC nothing      (suc n) δ i l r = cong₂ strictly (strict-same n _ l) (strict-same n _ r)

------------------------------------------------------------------------
-- A stream is an outcome in another order of memory: nothing is lost either way

encode : {A : Set} → List A → Status → Stream A
encode []       p = done p
encode (v ∷ vs) p = yield v (encode vs p)

encoded : {A : Set} (vs : List A) (p : Status) → decode (encode vs p) ≡ outcome vs p
encoded []       p = refl
encoded (v ∷ vs) p = cong (λ o → outcome (v ∷ answers o) (status o)) (encoded vs p)

decoded : {A : Set} (s : Stream A) → encode (answers (decode s)) (status (decode s)) ≡ s
decoded (yield v s) = cong (yield v) (decoded s)
decoded (done p)    = refl

------------------------------------------------------------------------
-- Appending is the runtime's `join`

spoil-decodes : {A : Set} (s : Stream A) → decode (spoil s) ≡ outcome (answers (decode s)) cut
spoil-decodes (yield v s) = cong (λ o → outcome (v ∷ answers o) (status o)) (spoil-decodes s)
spoil-decodes (done p)    = refl

append-decodes : {A : Set} (s t : Stream A) → decode (append s t) ≡ join (decode s) (decode t)
append-decodes (yield v s)      t = cong (λ o → outcome (v ∷ answers o) (status o)) (append-decodes s t)
append-decodes (done exhausted) t = refl
append-decodes (done cut)       t = spoil-decodes t

appended-decodes  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → decode (appended n δ t) ≡ search n δ t
appended-decodesC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
                  → decode (appendedC m n δ i l r) ≡ searchC m n δ i l r
appended-decodes n δ (ret v)        = refl
appended-decodes n δ (choice i l r) = appended-decodesC (decided i δ) n δ i l r
appended-decodes n δ fail           = refl
appended-decodesC (just false) n       δ i l r = appended-decodes n δ l
appended-decodesC (just true)  n       δ i l r = appended-decodes n δ r
appended-decodesC nothing      zero    δ i l r = refl
appended-decodesC nothing      (suc n) δ i l r =
  trans (append-decodes (appended n _ l) (appended n _ r)) (cong₂ join (appended-decodes n _ l) (appended-decodes n _ r))

------------------------------------------------------------------------
-- The walk is the appended stream, started behind a status `p` and followed by `k`

onto : {A : Set} → Status → Stream A → (Status → Stream A) → Stream A
onto p (yield v s) k = yield v (onto p s k)
onto p (done q)    k = k (both p q)

private
  onto-cong : {A : Set} (p : Status) (s : Stream A) {k k′ : Status → Stream A} → ((q : Status) → k q ≡ k′ q) → onto p s k ≡ onto p s k′
  onto-cong p (yield v s) same = cong (yield v) (onto-cong p s same)
  onto-cong p (done q)    same = same (both p q)

  onto-spoil : {A : Set} (p : Status) (t : Stream A) (k : Status → Stream A) → onto p (spoil t) k ≡ onto (both p cut) t k
  onto-spoil p         (yield v t) k = cong (yield v) (onto-spoil p t k)
  onto-spoil exhausted (done q)    k = refl
  onto-spoil cut       (done q)    k = refl

  onto-append : {A : Set} (p : Status) (s t : Stream A) (k : Status → Stream A) → onto p (append s t) k ≡ onto p s (λ q → onto q t k)
  onto-append p         (yield v s)      t k = cong (yield v) (onto-append p s t k)
  onto-append exhausted (done exhausted) t k = refl
  onto-append cut       (done exhausted) t k = refl
  onto-append p         (done cut)       t k = onto-spoil p t k

  onto-end : {A : Set} (s : Stream A) → onto exhausted s done ≡ s
  onto-end (yield v s) = cong (yield v) (onto-end s)
  onto-end (done q)    = refl

  both-cut : (p : Status) → both p cut ≡ cut
  both-cut exhausted = refl
  both-cut cut       = refl

  both-exhaustedʳ : (p : Status) → both p exhausted ≡ p
  both-exhaustedʳ exhausted = refl
  both-exhaustedʳ cut       = refl

walk-appends  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) (p : Status) (k : Status → Stream A) → walk n δ t p k ≡ onto p (appended n δ t) k
walk-appendsC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : Status) (k : Status → Stream A)
              → walkC m n δ i l r p k ≡ onto p (appendedC m n δ i l r) k
walk-appends n δ (ret v)        p k = cong (λ q → yield v (k q)) (sym (both-exhaustedʳ p))
walk-appends n δ (choice i l r) p k = walk-appendsC (decided i δ) n δ i l r p k
walk-appends n δ fail           p k = cong k (sym (both-exhaustedʳ p))
walk-appendsC (just false) n       δ i l r p k = walk-appends n δ l p k
walk-appendsC (just true)  n       δ i l r p k = walk-appends n δ r p k
walk-appendsC nothing      zero    δ i l r p k = cong k (sym (both-cut p))
walk-appendsC nothing      (suc n) δ i l r p k =
  trans (walk-appends n _ l p _)
    (trans (onto-cong p (appended n _ l) (λ q → walk-appends n _ r q k))
           (sym (onto-append p (appended n _ l) (appended n _ r) k)))

-- From any decision state. `stream n t` is this at `[]`.
walk-same : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → walk n δ t exhausted done ≡ appended n δ t
walk-same n δ t = trans (walk-appends n δ t exhausted done) (onto-end (appended n δ t))

walk-decodes : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → decode (walk n δ t exhausted done) ≡ search n δ t
walk-decodes n δ t = trans (cong decode (walk-same n δ t)) (appended-decodes n δ t)

------------------------------------------------------------------------
-- One outcome for all that is measured

data Engine : Set where
  strictᵉ waitingᵉ appendedᵉ walkedᵉ : Engine

outcome-of : {A : Set} → Engine → Nat → Decisions → Tree A → Outcome A
outcome-of strictᵉ   n δ t = strict n δ t
outcome-of waitingᵉ  n δ t = postponed n δ t
outcome-of appendedᵉ n δ t = decode (appended n δ t)
outcome-of walkedᵉ   n δ t = decode (walk n δ t exhausted done)

one-outcome : {A : Set} (e : Engine) (n : Nat) (δ : Decisions) (t : Tree A) → outcome-of e n δ t ≡ search n δ t
one-outcome strictᵉ   n δ t = strict-same n δ t
one-outcome waitingᵉ  n δ t = same-search n δ t
one-outcome appendedᵉ n δ t = appended-decodes n δ t
one-outcome walkedᵉ   n δ t = walk-decodes n δ t

------------------------------------------------------------------------
-- The clients. Each theorem speaks of the outcome of `search`; the clients never build it.

foldˡ : {A B : Set} → (B → A → B) → B → List A → B
foldˡ f b []       = b
foldˡ f b (v ∷ vs) = foldˡ f (f b v) vs

fold-decodes : {A B : Set} (f : B → A → B) (b : B) (s : Stream A) → fold f b s ≡ (foldˡ f b (answers (decode s)) , status (decode s))
fold-decodes f b (yield v s) = fold-decodes f (f b v) s
fold-decodes f b (done p)    = refl

fold-same : {A B : Set} (f : B → A → B) (b : B) (n : Nat) (t : Tree A)
          → fold f b (stream n t) ≡ (foldˡ f b (answers (search n [] t)) , status (search n [] t))
fold-same f b n t = trans (fold-decodes f b (stream n t)) (cong (λ o → foldˡ f b (answers o) , status o) (walk-decodes n [] t))

final-decodes : {A : Set} (s : Stream A) → final s ≡ status (decode s)
final-decodes (yield v s) = final-decodes s
final-decodes (done p)    = refl

final-same : {A : Set} (n : Nat) (t : Tree A) → final (stream n t) ≡ status (search n [] t)
final-same n t = trans (final-decodes (stream n t)) (cong status (walk-decodes n [] t))

firsts : {A : Set} → Nat → List A → List A
firsts zero    vs       = []
firsts (suc k) []       = []
firsts (suc k) (v ∷ vs) = v ∷ firsts k vs

take-decodes : {A : Set} (k : Nat) (s : Stream A) → front (take k s) ≡ firsts k (answers (decode s))
take-decodes zero    s           = refl
take-decodes (suc k) (yield v s) = cong (v ∷_) (take-decodes k s)
take-decodes (suc k) (done p)    = refl

take-same : {A : Set} (k n : Nat) (t : Tree A) → front (take k (stream n t)) ≡ firsts k (answers (search n [] t))
take-same k n t = trans (take-decodes k (stream n t)) (cong (λ o → firsts k (answers o)) (walk-decodes n [] t))

-- A status after `take` is a promise that nothing was left out.
whole-by : {A : Set} (k : Nat) (s : Stream A) (p : Status) → ended (take k s) ≡ just p → decode s ≡ outcome (front (take k s)) p
whole-by (suc k) (yield v s) p e = cong (λ o → outcome (v ∷ answers o) (status o)) (whole-by k s p e)
whole-by (suc k) (done q)    p e = cong (outcome []) (inside e)
  where
  -- By a function, since a match on `just a ≡ just b` wouldn't compute under transport in Cubical Agda.
  inside : {a b : Status} → just a ≡ just b → a ≡ b
  inside {a} e = cong (λ { (just c) → c ; nothing → a }) e

taken-whole : {A : Set} (k n : Nat) (t : Tree A) (p : Status) → ended (take k (stream n t)) ≡ just p
            → search n [] t ≡ outcome (front (take k (stream n t))) p
taken-whole k n t p e = trans (sym (walk-decodes n [] t)) (whole-by k (stream n t) p e)

-- So a stream that ends in `exhausted` has the runtime's guarantee: its positions are the derivations, one to one.
stream-exact : {A : Set} {v : A} (n : Nat) (t : Tree A) → Exhausted (final (stream n t)) → v ∈ answers (decode (stream n t)) ≅ Derivation [] t v
stream-exact {v = v} n t e =
  subst (λ o → v ∈ answers o ≅ Derivation [] t v) (sym (walk-decodes n [] t)) (exact n [] t (subst Exhausted (final-same n t) e))
