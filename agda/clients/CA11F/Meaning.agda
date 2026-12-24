{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, what a suspended state stands for: the outcome that the whole search
-- will have. A transition doesn't change it, so no pause does either, and a drained
-- state has nothing left but that outcome.
module CA11F.Meaning where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine

private variable
  A : Set

------------------------------------------------------------------------
-- Lists and statuses

++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-[] : (xs : List A) → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

onto-++ : (xs ys zs : List A) → onto xs ys ++ zs ≡ onto xs (ys ++ zs)
onto-++ []       ys zs = refl
onto-++ (x ∷ xs) ys zs = onto-++ xs (x ∷ ys) zs

onto-[] : (xs ys : List A) → onto xs [] ++ ys ≡ onto xs ys
onto-[] xs ys = onto-++ xs [] ys

both-assoc : (p q r : Status) → both (both p q) r ≡ both p (both q r)
both-assoc exhausted q r = refl
both-assoc cut       q r = refl

both-cut : (p q : Status) → both p (both cut q) ≡ cut
both-cut exhausted q = refl
both-cut cut       q = refl

both-exhaustedʳ : (p : Status) → both p exhausted ≡ p
both-exhaustedʳ exhausted = refl
both-exhaustedʳ cut       = refl

join-assoc : (a b c : Outcome A) → join (join a b) c ≡ join a (join b c)
join-assoc (outcome xs p) (outcome ys q) (outcome zs r) = outcome≡ (++-assoc xs ys zs) (both-assoc p q r)
  where
  outcome≡ : {A : Set} {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcome≡ refl refl = refl

------------------------------------------------------------------------
-- The meaning

-- What the pending items will yield, from left to right, each by the search of
-- Kics.Runtime with its own fuel and its own decisions.
rest : List (Item A) → Outcome A
rest []               = outcome [] exhausted
rest (item n δ t ∷ k) = join (search n δ t) (rest k)

-- The answers so far come first, and a cut that was met already counts.
after : List A → Status → Outcome A → Outcome A
after vs s o = outcome (onto vs (answers o)) (both s (status o))

⟦_⟧ : State A → Outcome A
⟦ state vs s k ⟧ = after vs s (rest k)

start-means : (n : Nat) (δ : Decisions) (t : Tree A) → ⟦ start n δ t ⟧ ≡ search n δ t
start-means n δ t with search n δ t
... | outcome xs p = outcome≡ (++-[] xs) (both-exhaustedʳ p)
  where
  outcome≡ : {A : Set} {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcome≡ refl refl = refl

------------------------------------------------------------------------
-- One transition

advance-means  : (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
               → ⟦ advance vs s n δ t k ⟧ ≡ after vs s (join (search n δ t) (rest k))
advanceC-means : (d : Maybe Bool) (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
               → ⟦ advanceC d vs s n δ i l r k ⟧ ≡ after vs s (join (searchC d n δ i l r) (rest k))
advance-means vs s n δ (ret v)        k = refl
advance-means vs s n δ (choice i l r) k = advanceC-means (decided i δ) vs s n δ i l r k
advance-means vs s n δ fail           k = refl
advanceC-means (just false) vs s n       δ i l r k = refl
advanceC-means (just true)  vs s n       δ i l r k = refl
advanceC-means nothing      vs s zero    δ i l r k = cong (outcome _) (sym (both-cut s (status (rest k))))
advanceC-means nothing      vs s (suc n) δ i l r k =
  cong (after vs s) (sym (join-assoc (search n ((i , false) ∷ δ) l) (search n ((i , true) ∷ δ) r) (rest k)))

step-means : (σ : State A) → ⟦ step σ ⟧ ≡ ⟦ σ ⟧
step-means (state vs s [])               = refl
step-means (state vs s (item n δ t ∷ k)) = advance-means vs s n δ t k

------------------------------------------------------------------------
-- Any number of them

resume-means : (q : Nat) (σ : State A) → ⟦ resume q σ ⟧ ≡ ⟦ σ ⟧
resume-means zero    σ                             = refl
resume-means (suc q) (state vs s [])               = refl
resume-means (suc q) (state vs s (item n δ t ∷ k)) = trans (resume-means q (advance vs s n δ t k)) (advance-means vs s n δ t k)

-- `resume` is `step` repeated.
resume-step : (q : Nat) (σ : State A) → resume (suc q) σ ≡ resume q (step σ)
resume-step zero    (state vs s [])      = refl
resume-step (suc q) (state vs s [])      = refl
resume-step q       (state vs s (_ ∷ _)) = refl

-- Two quotas, one after the other, are their sum: a pause leaves no trace.
resume-+ : (p q : Nat) (σ : State A) → resume q (resume p σ) ≡ resume (p + q) σ
resume-+ zero    q       σ                             = refl
resume-+ (suc p) zero    (state vs s [])               = refl
resume-+ (suc p) (suc q) (state vs s [])               = refl
resume-+ (suc p) q       (state vs s (item n δ t ∷ k)) = resume-+ p q (advance vs s n δ t k)

times : Nat → Nat → Nat
times zero    q = zero
times (suc m) q = q + times m q

slices-resume : (m q : Nat) (σ : State A) → slices m q σ ≡ resume (times m q) σ
slices-resume zero    q σ                     = refl
slices-resume (suc m) q (state vs s [])       = sym (stays (times (suc m) q) vs s)
  where
  stays : (q : Nat) (vs : List A) (s : Status) → resume q (state vs s []) ≡ state vs s []
  stays zero    vs s = refl
  stays (suc q) vs s = refl
slices-resume (suc m) q σ@(state _ _ (_ ∷ _)) = trans (slices-resume m q (resume q σ)) (resume-+ q (times m q) σ)

------------------------------------------------------------------------
-- A drained state

Drained : State A → Set
Drained (state _ _ [])      = ⊤
Drained (state _ _ (_ ∷ _)) = ⊥

-- What a client reads off a drained state. It never looks at a tree.
reported : State A → Outcome A
reported σ = outcome (so-far σ) (seen σ)

drained-means : (σ : State A) → Drained σ → ⟦ σ ⟧ ≡ reported σ
drained-means (state vs s []) d = cong (outcome _) (both-exhaustedʳ s)

-- Agreement with the search: the same answers in the same order, and the same status.
agrees : (q n : Nat) (δ : Decisions) (t : Tree A) → Drained (resume q (start n δ t)) → reported (resume q (start n δ t)) ≡ search n δ t
agrees q n δ t d =
  trans (sym (drained-means (resume q (start n δ t)) d)) (trans (resume-means q (start n δ t)) (start-means n δ t))

------------------------------------------------------------------------
-- A paused state

-- The answers so far are the BEGINNING of the final list, and never move. This is what
-- more fuel doesn't give (CA10E.Controls.not-a-prefix).
prefix : (σ : State A) → so-far σ ++ answers (rest (frontier σ)) ≡ answers ⟦ σ ⟧
prefix (state vs s k) = onto-[] vs (answers (rest k))

prefix-of-search : (q n : Nat) (δ : Decisions) (t : Tree A)
                 → so-far (resume q (start n δ t)) ++ answers (rest (frontier (resume q (start n δ t)))) ≡ answers (search n δ t)
prefix-of-search q n δ t =
  trans (prefix (resume q (start n δ t))) (cong answers (trans (resume-means q (start n δ t)) (start-means n δ t)))

-- A cut that was seen before the pause is final. The other status isn't.
cut-is-final : (σ : State A) → seen σ ≡ cut → status ⟦ σ ⟧ ≡ cut
cut-is-final σ e = cong (λ s → both s (status (rest (frontier σ)))) e

-- Taking the answers out splits the meaning, and nothing is lost or repeated.
collect-means : (σ : State A) → join (outcome (fst (collect σ)) exhausted) ⟦ snd (collect σ) ⟧ ≡ ⟦ σ ⟧
collect-means (state vs s k) = cong (λ xs → outcome xs (both s (status (rest k)))) (onto-[] vs (answers (rest k)))
