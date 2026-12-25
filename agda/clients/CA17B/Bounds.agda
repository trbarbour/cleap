{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17B, what one raise takes and holds, and whole rounds with a pause in each. The
-- counts are of transitions and list entries. They say nothing about the time to compute
-- a subtree, or about elapsed time.
module CA17B.Bounds where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto; length)
open import CA11F.Meaning using (++-[])
open import CA11F.Work using (total; cost)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Rounds using (Empty; module Kept; keeping; kept-from; repeating; same-rounds)
open import CA17B.Machine
open import CA17B.Same

private variable
  A : Set

private
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-comm : (m n : Nat) → m + n ≡ n + m
  +-comm zero    n = sym (+-zero n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

------------------------------------------------------------------------
-- One raise

-- Each untouched choice will be two items. So this sum doesn't change while it opens.
weight : State A → Nat
weight σ = (length (untouched σ) + length (untouched σ)) + length (ready σ)

step-weight : (σ : State A) → Preparing σ → weight (step σ) ≡ weight σ
step-weight (opening g vs (w ∷ ws) i k) p = trans (+-suc (m + m) _) (cong suc (trans (+-suc (m + m) _) (cong (_+ suc (length k)) (sym (+-suc m m)))))
  where m = length ws
step-weight (opening g vs []       i k) p = refl

-- So m waiting choices are 2m items.
opened-length : (g : Nat) (ws : List (Waiting A)) (k : List (Item A)) → length (Keep.opened g ws k) ≡ (length ws + length ws) + length k
opened-length g []                   k = refl
opened-length g (waits δ i l r ∷ ws) k = trans (opened-length g ws _) (trans (+-suc (m + m) _) (cong suc (trans (+-suc (m + m) _) (cong (_+ length k) (sym (+-suc m m))))))
  where m = length ws

-- It is over after exactly `to-open` transitions, and not before.
not-yet : (j : Nat) (σ : State A) → suc j ≤ to-open σ → Preparing (resume j σ)
not-yet j       (searching vs k ws)         p = ⊥-elim p
not-yet zero    (opening g vs ws i k)       p = tt
not-yet (suc j) (opening g vs (waits _ _ _ _ ∷ ws) i k) p = not-yet j (opening g vs ws _ _) p
not-yet (suc j) (opening g vs [] i k)       p = ⊥-elim p

then : (g : Nat) (vs : List A) (ws : List (Waiting A)) (i : Item A) (k : List (Item A))
     → resume (to-open (opening g vs ws i k)) (opening g vs ws i k) ≡ searching vs (Keep.opened g ws (i ∷ k)) []
then g vs []                   i k = refl
then g vs (waits _ _ _ _ ∷ ws) i k = then g vs ws _ _

------------------------------------------------------------------------
-- Rounds, each with one pause at any place, at which the answers are taken out too

-- Enough to end the round.
need : State A → Nat
need σ = to-open σ + total (Keep.now (closed σ))

-- The status if the round ended here. While choices are open it is `cut`.
standing : State A → Status
standing (searching _ _ ws)  = Keep.finished ws
standing (opening _ _ _ _ _) = cut

module _ {A : Set} where

  in-two : Nat → State A → Outcome A × State A
  in-two p σ = outcome (fst (collect ρ) ++ fst (collect τ)) (standing (snd (collect τ))) , snd (collect τ)
    where
    ρ τ : State A
    ρ = resume p σ
    τ = resume (need σ) (snd (collect ρ))

  paused-from : State A → List (Nat × Nat) → List (Outcome A)
  paused-from σ []               = []
  paused-from σ ((g , p) ∷ rest) = fst (in-two p (raise g σ)) ∷ paused-from (snd (in-two p (raise g σ))) rest

  private
    keep-more : (a b : Nat) (σ : Keep.State A) → Empty (Keep.now (Keep.resume a σ)) → Keep.resume (a + b) σ ≡ Keep.resume a σ
    keep-more zero    zero    σ                                   d = refl
    keep-more zero    (suc b) (Keep.state vs [] ws)               d = refl
    keep-more (suc a) b       (Keep.state vs [] ws)               d = refl
    keep-more (suc a) b       (Keep.state vs (item n δ t ∷ k) ws) d = keep-more a b (Keep.advance vs ws n δ t k) d

    -- A state that reaches CA14G's round after m transitions: with a pause at p, the round is the same.
    module _ (m : Nat) (σ : State A) (x : Keep.State A) (reaches : (r : Nat) → resume (m + r) σ ≡ lift (Keep.resume r x)) (e : need σ ≡ m + total (Keep.now x)) (p : Nat) where

      private
        T = total (Keep.now x)

        shifted : p + need σ ≡ m + (T + p)
        shifted = trans (cong (p +_) e) (trans (+-comm p (m + T)) (+-assoc m T p))

        ends : resume (need σ) (resume p σ) ≡ lift (Keep.resume T x)
        ends = trans (pause p (need σ) σ) (trans (cong (λ q → resume q σ) shifted) (trans (reaches (T + p)) (cong lift (keep-more T p x (Kept.drains T x (≤-refl T))))))

      same-round : in-two p σ ≡ (outcome (fst (Keep.collect (Keep.resume T x))) (Keep.finished (Keep.later (Keep.resume T x))) , lift (snd (Keep.collect (Keep.resume T x))))
      same-round = both≡ (outcome≡ (trans (taken (need σ) (resume p σ)) (cong (λ σ → fst (collect σ)) ends)) (cong standing rest≡)) rest≡
        where
        rest≡ : snd (collect (resume (need σ) (snd (collect (resume p σ))))) ≡ lift (snd (Keep.collect (Keep.resume T x)))
        rest≡ = trans (same-rest (need σ) (resume p σ)) (cong (λ σ → snd (collect σ)) ends)
        outcome≡ : {xs ys : List A} {s u : Status} → xs ≡ ys → s ≡ u → outcome xs s ≡ outcome ys u
        outcome≡ refl refl = refl
        both≡ : {B C : Set} {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → (b , c) ≡ (b′ , c′)
        both≡ refl refl = refl

    first-of : {B C : Set} {b b′ : B} {c c′ : C} → (b , c) ≡ (b′ , c′) → b ≡ b′
    first-of e = cong fst e

    second-of : {B C : Set} {b b′ : B} {c c′ : C} → (b , c) ≡ (b′ , c′) → c ≡ c′
    second-of e = cong snd e

    _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    refl ∷≡ refl = refl

    needs-raised : (g : Nat) (σ : Keep.State A) → Empty (Keep.now σ) → need (raise g (lift σ)) ≡ length (Keep.later σ) + total (Keep.now (Keep.raise g σ))
    needs-raised g (Keep.state vs [] [])                   d = refl
    needs-raised g (Keep.state vs [] (waits _ _ _ _ ∷ ws)) d = refl

    raised-round : (g p : Nat) (σ : Keep.State A) → Empty (Keep.now σ) → let ρ = Keep.resume (total (Keep.now (Keep.raise g σ))) (Keep.raise g σ) in
                   in-two p (raise g (lift σ)) ≡ (outcome (fst (Keep.collect ρ)) (Keep.finished (Keep.later ρ)) , lift (snd (Keep.collect ρ)))
    raised-round g p σ d = same-round (length (Keep.later σ)) (raise g (lift σ)) (Keep.raise g σ) (λ r → raised g r σ d) (needs-raised g σ d) p

  steps-of : List (Nat × Nat) → List Nat
  steps-of []               = []
  steps-of ((g , p) ∷ rest) = g ∷ steps-of rest

  paused-same : (δ : Decisions) (t : Tree A) (σ : Keep.State A) → Empty (Keep.now σ) → (rest : List (Nat × Nat)) → paused-from (lift σ) rest ≡ kept-from δ t σ (steps-of rest)
  paused-same δ t σ d []               = refl
  paused-same δ t σ d ((g , p) ∷ rest) =
    first-of (raised-round g p σ d) ∷≡ trans (cong (λ σ → paused-from σ rest) (second-of (raised-round g p σ d)))
      (paused-same δ t (snd (Keep.collect ρ)) (Kept.drains (total (Keep.now (Keep.raise g σ))) (Keep.raise g σ) (≤-refl (total (Keep.now (Keep.raise g σ))))) rest)
    where ρ = Keep.resume (total (Keep.now (Keep.raise g σ))) (Keep.raise g σ)

  -- The first round has limit n and a pause after p transitions, and then each has its own step and pause.
  pausing : Decisions → Tree A → (n p : Nat) → List (Nat × Nat) → List (Outcome A)
  pausing δ t n p rest = fst (in-two p (start n δ t)) ∷ paused-from (snd (in-two p (start n δ t))) rest

  same-as-kept : (δ : Decisions) (t : Tree A) (n p : Nat) (rest : List (Nat × Nat)) → pausing δ t n p rest ≡ keeping δ t n (steps-of rest)
  same-as-kept δ t n p rest = begun (cost n δ t + 0) (+-zero (cost n δ t)) (same-round 0 (start n δ t) (Keep.start n δ t) (λ r → lifted r (Keep.start n δ t)) refl p)
    where
    lifted : (r : Nat) (σ : Keep.State A) → resume r (lift σ) ≡ lift (Keep.resume r σ)
    lifted zero    σ                                   = refl
    lifted (suc r) (Keep.state vs [] ws)               = refl
    lifted (suc r) (Keep.state vs (item n δ t ∷ k) ws) = lifted r (Keep.advance vs ws n δ t k)
    begun : (T : Nat) → T ≡ cost n δ t → let ρ = Keep.resume T (Keep.start n δ t) in
            in-two p (start n δ t) ≡ (outcome (fst (Keep.collect ρ)) (Keep.finished (Keep.later ρ)) , lift (snd (Keep.collect ρ))) → pausing δ t n p rest ≡ keeping δ t n (steps-of rest)
    begun T refl e = first-of e ∷≡ trans (cong (λ σ → paused-from σ rest) (second-of e))
      (paused-same δ t (snd (Keep.collect (Keep.resume T (Keep.start n δ t)))) (Kept.drains T (Keep.start n δ t) (subst (_≤ T) (sym (+-zero T)) (≤-refl T))) rest)

  -- And so the same as beginning again from the root in each round.
  same-as-repeated : (δ : Decisions) (t : Tree A) (n p : Nat) (rest : List (Nat × Nat)) → pausing δ t n p rest ≡ repeating δ t n (steps-of rest)
  same-as-repeated δ t n p rest = trans (same-as-kept δ t n p rest) (same-rounds δ t n (steps-of rest))
