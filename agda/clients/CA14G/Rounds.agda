{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G: both machines do what `Bands` says, whatever the pauses. So for any list
-- of limits they return the same answers in the same order in every round, with the
-- status of Kics.Runtime's search at that limit. `Work` below counts their transitions
-- exactly: the one that keeps what waits does no transition twice, and the one that
-- begins again pays for a whole search in every round.
module CA14G.Rounds where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine as F using (Item; item; onto)
open import CA11F.Meaning using (++-assoc; ++-[]; onto-++; onto-[]; both-assoc; both-exhaustedʳ; rest)
open import CA11F.Work using (cost; costC; total; +-assoc; +-mono; ≤-+)
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Counts using (last-limit)

private variable
  A : Set

private
  zero-of : {n : Nat} → n ≤ zero → n ≡ zero
  zero-of {zero} p = refl

  ≤-of : {m n : Nat} → m ≡ n → m ≤ n
  ≤-of {m} refl = ≤-refl m

-- By recursion, so that no equation between lists has to be matched on.
Empty : {B : Set} → List B → Set
Empty []      = ⊤
Empty (_ ∷ _) = ⊥

------------------------------------------------------------------------
-- The machine that keeps

module Kept where
  open Keep

  -- When this round is over: all its answers, and all that will wait, from left to right.
  answered : State A → List A
  answered (state vs k ws) = onto vs (found k)

  waiting : State A → List (Waiting A)
  waiting (state vs k ws) = onto ws (left-by k)

  so-far : State A → List A
  so-far σ = onto (latest σ) []

  advance-answered  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                    → answered (advance vs ws n δ t k) ≡ onto vs (answers (search n δ t) ++ found k)
  advanceC-answered : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                    → answered (advanceC d vs ws n δ i l r k) ≡ onto vs (answers (searchC d n δ i l r) ++ found k)
  advance-answered vs ws n δ (ret _)        k = refl
  advance-answered vs ws n δ (choice i l r) k = advanceC-answered (decided i δ) vs ws n δ i l r k
  advance-answered vs ws n δ fail           k = refl
  advanceC-answered (just false) vs ws n       δ i l r k = refl
  advanceC-answered (just true)  vs ws n       δ i l r k = refl
  advanceC-answered nothing      vs ws zero    δ i l r k = refl
  advanceC-answered nothing      vs ws (suc n) δ i l r k = cong (onto vs) (sym (++-assoc (answers (search n _ l)) _ (found k)))

  advance-waiting  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                   → waiting (advance vs ws n δ t k) ≡ onto ws (defer n δ t ++ left-by k)
  advanceC-waiting : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                   → waiting (advanceC d vs ws n δ i l r k) ≡ onto ws (deferC d n δ i l r ++ left-by k)
  advance-waiting vs ws n δ (ret _)        k = refl
  advance-waiting vs ws n δ (choice i l r) k = advanceC-waiting (decided i δ) vs ws n δ i l r k
  advance-waiting vs ws n δ fail           k = refl
  advanceC-waiting (just false) vs ws n       δ i l r k = refl
  advanceC-waiting (just true)  vs ws n       δ i l r k = refl
  advanceC-waiting nothing      vs ws zero    δ i l r k = refl
  advanceC-waiting nothing      vs ws (suc n) δ i l r k = cong (onto ws) (sym (++-assoc (defer n _ l) _ (left-by k)))

  -- A pause changes neither.
  resume-answered : (q : Nat) (σ : State A) → answered (resume q σ) ≡ answered σ
  resume-answered zero    σ                              = refl
  resume-answered (suc q) (state vs [] ws)               = refl
  resume-answered (suc q) (state vs (item n δ t ∷ k) ws) = trans (resume-answered q (advance vs ws n δ t k)) (advance-answered vs ws n δ t k)

  resume-waiting : (q : Nat) (σ : State A) → waiting (resume q σ) ≡ waiting σ
  resume-waiting zero    σ                              = refl
  resume-waiting (suc q) (state vs [] ws)               = refl
  resume-waiting (suc q) (state vs (item n δ t ∷ k) ws) = trans (resume-waiting q (advance vs ws n δ t k)) (advance-waiting vs ws n δ t k)

  opened-sides : (g : Nat) (ws us : List (Waiting A)) → opened g ws (sides g us) ≡ sides g (onto ws us)
  opened-sides g []                   us = refl
  opened-sides g (waits δ i l r ∷ ws) us = opened-sides g ws (waits δ i l r ∷ us)

  --------------------------------------------------------------------
  -- The transitions left in this round: CA11F's count of what is pending

  advance-work  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                → suc (total (now (advance vs ws n δ t k))) ≡ cost n δ t + total k
  advanceC-work : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                → suc (total (now (advanceC d vs ws n δ i l r k))) ≡ costC d n δ i l r + total k
  advance-work vs ws n δ (ret _)        k = refl
  advance-work vs ws n δ (choice i l r) k = advanceC-work (decided i δ) vs ws n δ i l r k
  advance-work vs ws n δ fail           k = refl
  advanceC-work (just false) vs ws n       δ i l r k = refl
  advanceC-work (just true)  vs ws n       δ i l r k = refl
  advanceC-work nothing      vs ws zero    δ i l r k = refl
  advanceC-work nothing      vs ws (suc n) δ i l r k = cong suc (sym (+-assoc (cost n _ l) _ (total k)))

  drains : (q : Nat) (σ : State A) → total (now σ) ≤ q → Empty (now (resume q σ))
  drains zero    (state vs [] ws)               p = tt
  drains zero    (state vs (item n δ t ∷ k) ws) p = ⊥-elim (subst (λ m → m ≤ zero) (sym (advance-work vs ws n δ t k)) p)
  drains (suc q) (state vs [] ws)               p = tt
  drains (suc q) (state vs (item n δ t ∷ k) ws) p =
    drains q (advance vs ws n δ t k) (subst (λ m → m ≤ suc q) (sym (advance-work vs ws n δ t k)) p)

  --------------------------------------------------------------------
  -- Rounds

  module _ (δ : Decisions) (t : Tree A) where

    -- The round with limit n is over: nothing is pending, and what waits is what that
    -- limit leaves from the root.
    Over : Nat → State A → Set
    Over n σ = Empty (now σ) × (onto (later σ) [] ≡ defer n δ t)

    private
      is-over : (n : Nat) (σ : State A) → Empty (now σ) → waiting σ ≡ defer n δ t → Over n σ
      is-over n (state vs [] ws) d w = tt , w

      all-answered : (σ : State A) → Empty (now σ) → so-far σ ≡ answered σ
      all-answered (state vs [] ws) d = refl

    first-over : (n q : Nat) → Empty (now (resume q (start n δ t))) → Over n (resume q (start n δ t))
    first-over n q d = is-over n (resume q (start n δ t)) d (trans (resume-waiting q (start n δ t)) (++-[] (defer n δ t)))

    first-answers : (n q : Nat) → Empty (now (resume q (start n δ t))) → so-far (resume q (start n δ t)) ≡ answers (search n δ t)
    first-answers n q d = trans (all-answered (resume q (start n δ t)) d) (trans (resume-answered q (start n δ t)) (++-[] (answers (search n δ t))))

    raised-now : (n g : Nat) (σ : State A) → Over n σ → now (raise g σ) ≡ sides g (defer n δ t)
    raised-now n g (state vs [] ws) (d , w) = trans (opened-sides g ws []) (cong (sides g) w)

    next-over : (n g q : Nat) (σ : State A) → Over n σ → Empty (now (resume q (raise g σ))) → Over (n + suc g) (resume q (raise g σ))
    next-over n g q σ@(state vs [] ws) o@(_ , w) d =
      is-over (n + suc g) (resume q (raise g σ)) d (trans (resume-waiting q (raise g σ)) (trans (cong left-by (raised-now n g σ o)) (deeper n g δ t)))

    -- A round adds its band at the end, in the order of the tree.
    next-answers : (n g q : Nat) (σ : State A) → Over n σ → Empty (now (resume q (raise g σ))) → so-far (resume q (raise g σ)) ≡ so-far σ ++ band n g δ t
    next-answers n g q σ@(state vs [] ws) o@(_ , w) d =
      trans (all-answered (resume q (raise g σ)) d) (trans (resume-answered q (raise g σ))
        (trans (sym (onto-[] vs (found (opened g ws [])))) (cong (onto vs [] ++_) (trans (cong found (raised-now n g σ o)) (below n g δ t)))))

    over-status : (n : Nat) (σ : State A) → Over n σ → finished (later σ) ≡ status (search n δ t)
    over-status n (state vs [] ws) (d , w) = trans (trans (turned ws) (cong finished w)) (same-status n δ t)
      where
      stays : (ws us : List (Waiting A)) (u : Waiting A) → finished (onto ws (u ∷ us)) ≡ cut
      stays []       us u = refl
      stays (w ∷ ws) us u = stays ws (u ∷ us) w
      turned : (ws : List (Waiting A)) → finished ws ≡ finished (onto ws [])
      turned []       = refl
      turned (w ∷ ws) = sym (stays ws [] w)

------------------------------------------------------------------------
-- The machine that begins again

module Repeated where
  open Again

  itemᴬ : Left → Decisions → Tree A → List A
  itemᴬ (before n g) δ t = band n g δ t
  itemᴬ (within n)   δ t = answers (search n δ t)

  limit : Left → Nat
  limit (before n g) = n + suc g
  limit (within n)   = n

  foundᴬ : List (Item′ A) → List A
  foundᴬ []                = []
  foundᴬ (item′ f δ t ∷ k) = itemᴬ f δ t ++ foundᴬ k

  statusᴬ : List (Item′ A) → Status
  statusᴬ []                = exhausted
  statusᴬ (item′ f δ t ∷ k) = both (status (search (limit f) δ t)) (statusᴬ k)

  answered : State A → List A
  answered (state vs s k) = onto vs (foundᴬ k)

  ending : State A → Status
  ending (state vs s k) = both s (statusᴬ k)

  private
    itemC : Maybe Bool → Left → Decisions → ID → Tree A → Tree A → List A
    itemC d (before n g) δ i l r = bandC d n g δ i l r
    itemC d (within n)   δ i l r = answers (searchC d n δ i l r)

    itemC-is : (f : Left) (δ : Decisions) (i : ID) (l r : Tree A) → itemᴬ f δ (choice i l r) ≡ itemC (decided i δ) f δ i l r
    itemC-is (before n g) δ i l r = refl
    itemC-is (within n)   δ i l r = refl

  advance-answered  : (vs : List A) (s : Status) (f : Left) (δ : Decisions) (t : Tree A) (k : List (Item′ A))
                    → answered (advance vs s f δ t k) ≡ onto vs (itemᴬ f δ t ++ foundᴬ k)
  advanceC-answered : (d : Maybe Bool) (vs : List A) (s : Status) (f : Left) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item′ A))
                    → answered (advanceC d vs s f δ i l r k) ≡ onto vs (itemC d f δ i l r ++ foundᴬ k)
  advance-answered vs s (before _ _) δ (ret _)        k = refl
  advance-answered vs s (within _)   δ (ret _)        k = refl
  advance-answered vs s (before n g) δ (choice i l r) k = advanceC-answered (decided i δ) vs s (before n g) δ i l r k
  advance-answered vs s (within n)   δ (choice i l r) k = advanceC-answered (decided i δ) vs s (within n) δ i l r k
  advance-answered vs s (before _ _) δ fail           k = refl
  advance-answered vs s (within _)   δ fail           k = refl
  advanceC-answered (just false) vs s (before n g)       δ i l r k = refl
  advanceC-answered (just false) vs s (within n)         δ i l r k = refl
  advanceC-answered (just true)  vs s (before n g)       δ i l r k = refl
  advanceC-answered (just true)  vs s (within n)         δ i l r k = refl
  advanceC-answered nothing      vs s (before zero g)    δ i l r k = cong (onto vs) (sym (++-assoc (answers (search g _ l)) _ (foundᴬ k)))
  advanceC-answered nothing      vs s (before (suc n) g) δ i l r k = cong (onto vs) (sym (++-assoc (band n g _ l) _ (foundᴬ k)))
  advanceC-answered nothing      vs s (within zero)      δ i l r k = refl
  advanceC-answered nothing      vs s (within (suc n))   δ i l r k = cong (onto vs) (sym (++-assoc (answers (search n _ l)) _ (foundᴬ k)))

  private
    both-cut : (p q : Status) → both p (both cut q) ≡ both cut q
    both-cut exhausted q = refl
    both-cut cut       q = refl

  advance-ending  : (vs : List A) (s : Status) (f : Left) (δ : Decisions) (t : Tree A) (k : List (Item′ A))
                  → ending (advance vs s f δ t k) ≡ both s (both (status (search (limit f) δ t)) (statusᴬ k))
  advanceC-ending : (d : Maybe Bool) (vs : List A) (s : Status) (f : Left) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item′ A))
                  → ending (advanceC d vs s f δ i l r k) ≡ both s (both (status (searchC d (limit f) δ i l r)) (statusᴬ k))
  advance-ending vs s (before _ _) δ (ret _)        k = refl
  advance-ending vs s (within _)   δ (ret _)        k = refl
  advance-ending vs s f            δ (choice i l r) k = advanceC-ending (decided i δ) vs s f δ i l r k
  advance-ending vs s f            δ fail           k = refl
  advanceC-ending (just false) vs s f                  δ i l r k = refl
  advanceC-ending (just true)  vs s f                  δ i l r k = refl
  advanceC-ending nothing      vs s (before zero g)    δ i l r k = cong (both s) (sym (both-assoc (status (search g _ l)) _ (statusᴬ k)))
  advanceC-ending nothing      vs s (before (suc n) g) δ i l r k = cong (both s) (sym (both-assoc (status (search (n + suc g) _ l)) _ (statusᴬ k)))
  advanceC-ending nothing      vs s (within zero)      δ i l r k = sym (both-cut s (statusᴬ k))
  advanceC-ending nothing      vs s (within (suc n))   δ i l r k = cong (both s) (sym (both-assoc (status (search n _ l)) _ (statusᴬ k)))

  resume-answered : (q : Nat) (σ : State A) → answered (resume q σ) ≡ answered σ
  resume-answered zero    σ                              = refl
  resume-answered (suc q) (state vs s [])                = refl
  resume-answered (suc q) (state vs s (item′ f δ t ∷ k)) = trans (resume-answered q (advance vs s f δ t k)) (advance-answered vs s f δ t k)

  resume-ending : (q : Nat) (σ : State A) → ending (resume q σ) ≡ ending σ
  resume-ending zero    σ                              = refl
  resume-ending (suc q) (state vs s [])                = refl
  resume-ending (suc q) (state vs s (item′ f δ t ∷ k)) = trans (resume-ending q (advance vs s f δ t k)) (advance-ending vs s f δ t k)

  -- Its transitions are those of a whole search with the new limit.
  totalᴬ : List (Item′ A) → Nat
  totalᴬ []                = zero
  totalᴬ (item′ f δ t ∷ k) = cost (limit f) δ t + totalᴬ k

  advance-work  : (vs : List A) (s : Status) (f : Left) (δ : Decisions) (t : Tree A) (k : List (Item′ A))
                → suc (totalᴬ (frontier (advance vs s f δ t k))) ≡ cost (limit f) δ t + totalᴬ k
  advanceC-work : (d : Maybe Bool) (vs : List A) (s : Status) (f : Left) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item′ A))
                → suc (totalᴬ (frontier (advanceC d vs s f δ i l r k))) ≡ costC d (limit f) δ i l r + totalᴬ k
  advance-work vs s (before _ _) δ (ret _)        k = refl
  advance-work vs s (within _)   δ (ret _)        k = refl
  advance-work vs s f            δ (choice i l r) k = advanceC-work (decided i δ) vs s f δ i l r k
  advance-work vs s f            δ fail           k = refl
  advanceC-work (just false) vs s f                  δ i l r k = refl
  advanceC-work (just true)  vs s f                  δ i l r k = refl
  advanceC-work nothing      vs s (before zero g)    δ i l r k = cong suc (sym (+-assoc (cost g _ l) _ (totalᴬ k)))
  advanceC-work nothing      vs s (before (suc n) g) δ i l r k = cong suc (sym (+-assoc (cost (n + suc g) _ l) _ (totalᴬ k)))
  advanceC-work nothing      vs s (within zero)      δ i l r k = refl
  advanceC-work nothing      vs s (within (suc n))   δ i l r k = cong suc (sym (+-assoc (cost n _ l) _ (totalᴬ k)))

  drains : (q : Nat) (σ : State A) → totalᴬ (frontier σ) ≤ q → Empty (frontier (resume q σ))
  drains zero    (state vs s [])                p = tt
  drains zero    (state vs s (item′ f δ t ∷ k)) p = ⊥-elim (subst (λ m → m ≤ zero) (sym (advance-work vs s f δ t k)) p)
  drains (suc q) (state vs s [])                p = tt
  drains (suc q) (state vs s (item′ f δ t ∷ k)) p =
    drains q (advance vs s f δ t k) (subst (λ m → m ≤ suc q) (sym (advance-work vs s f δ t k)) p)

  reported : State A → Outcome A
  reported σ = outcome (onto (latest σ) []) (seen σ)

  private
    drained : (σ : State A) → Empty (frontier σ) → reported σ ≡ outcome (answered σ) (ending σ)
    drained (state vs s []) d = cong (outcome (onto vs [])) (sym (both-exhaustedʳ s))

    outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
    outcome≡ refl refl = refl

  first-round : (n q : Nat) (δ : Decisions) (t : Tree A) → Empty (frontier (resume q (start n δ t))) → reported (resume q (start n δ t)) ≡ search n δ t
  first-round n q δ t d = trans (drained (resume q (start n δ t)) d)
    (outcome≡ (trans (resume-answered q (start n δ t)) (++-[] _)) (trans (resume-ending q (start n δ t)) (both-exhaustedʳ _)))

  next-round : (n g q : Nat) (δ : Decisions) (t : Tree A) → Empty (frontier (resume q (restart n g δ t)))
             → reported (resume q (restart n g δ t)) ≡ outcome (band n g δ t) (status (search (n + suc g) δ t))
  next-round n g q δ t d = trans (drained (resume q (restart n g δ t)) d)
    (outcome≡ (trans (resume-answered q (restart n g δ t)) (++-[] _)) (trans (resume-ending q (restart n g δ t)) (both-exhaustedʳ _)))

------------------------------------------------------------------------
-- Any list of limits: the same rounds from both, answers in order and status

module _ {A : Set} (δ : Decisions) (t : Tree A) where

  -- What each round has to return. The next limit is the last one and g + 1.
  expected : Nat → List Nat → List (Outcome A)
  expected n []       = []
  expected n (g ∷ gs) = outcome (band n g δ t) (status (search (n + suc g) δ t)) ∷ expected (n + suc g) gs

  -- Each round is run to its end, and its answers are taken out.
  kept-from : Keep.State A → List Nat → List (Outcome A)
  kept-from σ []       = []
  kept-from σ (g ∷ gs) = outcome (fst (Keep.collect ρ)) (Keep.finished (Keep.later ρ)) ∷ kept-from (snd (Keep.collect ρ)) gs
    where ρ = Keep.resume (total (Keep.now (Keep.raise g σ))) (Keep.raise g σ)

  again-from : Nat → List Nat → List (Outcome A)
  again-from n []       = []
  again-from n (g ∷ gs) = Repeated.reported (Again.resume (cost (n + suc g) δ t) (Again.restart n g δ t)) ∷ again-from (n + suc g) gs

  keeping repeating : Nat → List Nat → List (Outcome A)
  keeping n gs = outcome (fst (Keep.collect ρ)) (Keep.finished (Keep.later ρ)) ∷ kept-from (snd (Keep.collect ρ)) gs
    where ρ = Keep.resume (cost n δ t) (Keep.start n δ t)
  repeating n gs = Repeated.reported (Again.resume (cost n δ t) (Again.start n δ t)) ∷ again-from n gs

  private
    +-zero : (m : Nat) → m + 0 ≡ m
    +-zero zero    = refl
    +-zero (suc m) = cong suc (+-zero m)

    _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    refl ∷≡ refl = refl

    outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
    outcome≡ refl refl = refl

    kept-rounds : (n : Nat) (k : List (Item A)) (ws : List (Waiting A)) → Kept.Over δ t n (Keep.state [] k ws) → (gs : List Nat)
                → kept-from (Keep.state [] k ws) gs ≡ expected n gs
    kept-rounds n k ws o []       = refl
    kept-rounds n k ws o (g ∷ gs) =
      outcome≡ (Kept.next-answers δ t n g q σ o d) (Kept.over-status δ t (n + suc g) (Keep.resume q (Keep.raise g σ)) over) ∷≡ kept-rounds (n + suc g) _ _ over gs
      where
      σ = Keep.state [] k ws
      q = total (Keep.now (Keep.raise g σ))
      d = Kept.drains q (Keep.raise g σ) (≤-refl q)
      over = Kept.next-over δ t n g q σ o d

  keeping-is : (n : Nat) (gs : List Nat) → keeping n gs ≡ search n δ t ∷ expected n gs
  keeping-is n gs = outcome≡ (Kept.first-answers δ t n q d) (Kept.over-status δ t n (Keep.resume q (Keep.start n δ t)) over) ∷≡ kept-rounds n _ _ over gs
    where
    q = cost n δ t
    d = Kept.drains q (Keep.start n δ t) (≤-of (+-zero q))
    over = Kept.first-over δ t n q d

  private
    repeated-rounds : (n : Nat) (gs : List Nat) → again-from n gs ≡ expected n gs
    repeated-rounds n []       = refl
    repeated-rounds n (g ∷ gs) = Repeated.next-round n g (cost (n + suc g) δ t) δ t
      (Repeated.drains (cost (n + suc g) δ t) (Again.restart n g δ t) (≤-of (+-zero (cost (n + suc g) δ t)))) ∷≡ repeated-rounds (n + suc g) gs

  repeating-is : (n : Nat) (gs : List Nat) → repeating n gs ≡ search n δ t ∷ expected n gs
  repeating-is n gs =
    Repeated.first-round n (cost n δ t) δ t (Repeated.drains (cost n δ t) (Again.start n δ t) (≤-of (+-zero (cost n δ t)))) ∷≡ repeated-rounds n gs

  same-rounds : (n : Nat) (gs : List Nat) → keeping n gs ≡ repeating n gs
  same-rounds n gs = trans (keeping-is n gs) (sym (repeating-is n gs))

  -- A client may change from the first to the second between any two rounds. It can so
  -- let go of all that waits when that is too much, and still gets the same rounds.
  changing : (n : Nat) (gs hs : List Nat) → keeping n gs ++ again-from (last-limit n gs) hs ≡ repeating n (gs ++ hs)
  changing n gs hs = trans (cong (_++ again-from (last-limit n gs) hs) (keeping-is n gs))
    (trans (cong (search n δ t ∷_) (go n gs)) (sym (repeating-is n (gs ++ hs))))
    where
    go : (n : Nat) (gs : List Nat) → expected n gs ++ again-from (last-limit n gs) hs ≡ expected n (gs ++ hs)
    go n []       = repeated-rounds n hs
    go n (g ∷ gs) = cong (_ ∷_) (go (n + suc g) gs)
