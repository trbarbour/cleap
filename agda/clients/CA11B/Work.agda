{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B: a model of the work that a demand causes, with proofs about the model.
-- Work is the number of nodes of the tree that are entered. That the compiled program
-- does this much isn't proved: agda/ca11b/demand.py counts, and compares.
module CA11B.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA10D.Workloads using (length)
open import Agda.Builtin.Nat using (_-_)

-- What the strict join does for any demand, and the waiting one for a full one.
whole  : {A : Set} → Nat → Decisions → Tree A → Nat
wholeC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
whole n δ (ret _)        = 1
whole n δ fail           = 1
whole n δ (choice i l r) = suc (wholeC (decided i δ) n δ i l r)
wholeC (just false) n       δ i l r = whole n δ l
wholeC (just true)  n       δ i l r = whole n δ r
wholeC nothing      zero    δ i l r = 0
wholeC nothing      (suc n) δ i l r = whole n ((i , false) ∷ δ) l + whole n ((i , true) ∷ δ) r

-- `both cut _ = cut`: after a cut on the left the right side isn't looked at.
unless-cut : Status → Nat → Nat
unless-cut exhausted n = n
unless-cut cut       n = 0

for-status  : {A : Set} → Nat → Decisions → Tree A → Nat
for-statusC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
for-status n δ (ret _)        = 1
for-status n δ fail           = 1
for-status n δ (choice i l r) = suc (for-statusC (decided i δ) n δ i l r)
for-statusC (just false) n       δ i l r = for-status n δ l
for-statusC (just true)  n       δ i l r = for-status n δ r
for-statusC nothing      zero    δ i l r = 0
for-statusC nothing      (suc n) δ i l r =
  for-status n ((i , false) ∷ δ) l
    + unless-cut (status (search n ((i , false) ∷ δ) l)) (for-status n ((i , true) ∷ δ) r)

-- The first k answers. The right side is asked for those that the left one didn't have.
for-first  : {A : Set} → Nat → Nat → Decisions → Tree A → Nat
for-firstC : {A : Set} → Nat → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
for-first zero    n δ t              = 0
for-first (suc k) n δ (ret _)        = 1
for-first (suc k) n δ fail           = 1
for-first (suc k) n δ (choice i l r) = suc (for-firstC (suc k) (decided i δ) n δ i l r)
for-firstC k (just false) n       δ i l r = for-first k n δ l
for-firstC k (just true)  n       δ i l r = for-first k n δ r
for-firstC k nothing      zero    δ i l r = 0
for-firstC k nothing      (suc n) δ i l r =
  for-first k n ((i , false) ∷ δ) l
    + for-first (k - length (answers (search n ((i , false) ∷ δ) l))) n ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- No demand costs more than all

≤-+ : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
≤-+ zero    zero    c d p q = q
≤-+ zero    (suc b) c d p q = ≤-suc c (b + d) (≤-+ zero b c d tt q)
≤-+ (suc a) (suc b) c d p q = ≤-+ a b c d p q

status-most  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → for-status n δ t ≤ whole n δ t
status-mostC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → for-statusC m n δ i l r ≤ wholeC m n δ i l r
status-most n δ (ret _)        = tt
status-most n δ fail           = tt
status-most n δ (choice i l r) = status-mostC (decided i δ) n δ i l r
status-mostC (just false) n       δ i l r = status-most n δ l
status-mostC (just true)  n       δ i l r = status-most n δ r
status-mostC nothing      zero    δ i l r = tt
status-mostC nothing      (suc n) δ i l r =
  ≤-+ (for-status n δˡ l) (whole n δˡ l) _ (whole n δʳ r)
    (status-most n δˡ l) (skipped (status (search n δˡ l)) (for-status n δʳ r) (whole n δʳ r) (status-most n δʳ r))
  where
  δˡ δʳ : Decisions
  δˡ = (i , false) ∷ δ
  δʳ = (i , true) ∷ δ
  skipped : (s : Status) (a b : Nat) → a ≤ b → unless-cut s a ≤ b
  skipped exhausted a b p = p
  skipped cut       a b p = tt

first-most  : {A : Set} (k n : Nat) (δ : Decisions) (t : Tree A) → for-first k n δ t ≤ whole n δ t
first-mostC : {A : Set} (k : Nat) (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → for-firstC k m n δ i l r ≤ wholeC m n δ i l r
first-most zero    n δ t              = tt
first-most (suc k) n δ (ret _)        = tt
first-most (suc k) n δ fail           = tt
first-most (suc k) n δ (choice i l r) = first-mostC (suc k) (decided i δ) n δ i l r
first-mostC k (just false) n       δ i l r = first-most k n δ l
first-mostC k (just true)  n       δ i l r = first-most k n δ r
first-mostC k nothing      zero    δ i l r = tt
first-mostC k nothing      (suc n) δ i l r =
  ≤-+ (for-first k n δˡ l) (whole n δˡ l) (for-first k′ n δʳ r) (whole n δʳ r) (first-most k n δˡ l) (first-most k′ n δʳ r)
  where
  δˡ δʳ : Decisions
  δˡ = (i , false) ∷ δ
  δʳ = (i , true) ∷ δ
  k′ : Nat
  k′ = k - length (answers (search n δˡ l))

------------------------------------------------------------------------
-- When waiting saves nothing. The status `exhausted` is known only when all has been
-- seen. And who asks for more answers than there are has seen everything, so finding
-- that there is none costs a full search.

exhausted-costs-all  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search n δ t)) → for-status n δ t ≡ whole n δ t
exhausted-costs-allC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
                     → Exhausted (status (searchC m n δ i l r)) → for-statusC m n δ i l r ≡ wholeC m n δ i l r
exhausted-costs-all n δ (ret _)        e = refl
exhausted-costs-all n δ fail           e = refl
exhausted-costs-all n δ (choice i l r) e = cong suc (exhausted-costs-allC (decided i δ) n δ i l r e)
exhausted-costs-allC (just false) n       δ i l r e = exhausted-costs-all n δ l e
exhausted-costs-allC (just true)  n       δ i l r e = exhausted-costs-all n δ r e
exhausted-costs-allC nothing      (suc n) δ i l r e =
  parts (status (search n _ l)) (status (search n _ r)) e (exhausted-costs-all n _ l) (exhausted-costs-all n _ r)
  where
  parts : (p q : Status) {a b c d : Nat} → Exhausted (both p q) → (Exhausted p → a ≡ b) → (Exhausted q → c ≡ d)
        → a + unless-cut p c ≡ b + d
  parts exhausted exhausted e f g with f tt | g tt
  ... | refl | refl = refl

private
  infix 4 _<_
  _<_ : Nat → Nat → Set
  m < n = suc m ≤ n

  length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  -- What is still wanted when `a` of the `k` have come.
  over-left : (a b k : Nat) → a + b < k → a < k
  over-left zero    b (suc k) p = tt
  over-left (suc a) b (suc k) p = over-left a b k p

  over-right : (a b k : Nat) → a + b < k → b < k - a
  over-right zero    b k       p = p
  over-right (suc a) b (suc k) p = over-right a b k p

none-left-costs-all  : {A : Set} (k n : Nat) (δ : Decisions) (t : Tree A) → length (answers (search n δ t)) < k → for-first k n δ t ≡ whole n δ t
none-left-costs-allC : {A : Set} (k : Nat) (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
                     → length (answers (searchC m n δ i l r)) < k → for-firstC k m n δ i l r ≡ wholeC m n δ i l r
none-left-costs-all (suc k) n δ (ret _)        p = refl
none-left-costs-all (suc k) n δ fail           p = refl
none-left-costs-all (suc k) n δ (choice i l r) p = cong suc (none-left-costs-allC (suc k) (decided i δ) n δ i l r p)
none-left-costs-allC k (just false) n       δ i l r p = none-left-costs-all k n δ l p
none-left-costs-allC k (just true)  n       δ i l r p = none-left-costs-all k n δ r p
none-left-costs-allC k nothing      zero    δ i l r p = refl
none-left-costs-allC k nothing      (suc n) δ i l r p =
  plus (none-left-costs-all k n _ l (over-left (length xs) (length ys) k counted))
       (none-left-costs-all (k - length xs) n _ r (over-right (length xs) (length ys) k counted))
  where
  xs ys : List _
  xs = answers (search n ((i , false) ∷ δ) l)
  ys = answers (search n ((i , true) ∷ δ) r)
  counted : length xs + length ys < k
  counted = subst′ (length-++ xs ys) p
    where
    subst′ : {a b : Nat} → a ≡ b → a < k → b < k
    subst′ refl q = q
  plus : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  plus refl refl = refl

------------------------------------------------------------------------
-- When it saves: at an open choice whose left side is cut, the right side costs
-- nothing, however large it is.

cut-left-skips : {A : Set} (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
               → decided i δ ≡ nothing → status (search n ((i , false) ∷ δ) l) ≡ cut
               → for-status (suc n) δ (choice i l r) ≡ suc (for-status n ((i , false) ∷ δ) l)
cut-left-skips n δ i l r open-here is-cut rewrite open-here | is-cut = cong suc (plus-zero _)
  where
  plus-zero : (a : Nat) → a + 0 ≡ a
  plus-zero zero    = refl
  plus-zero (suc a) = cong suc (plus-zero a)
