{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17C: with any threshold, every round returns what CA14G's two searches return,
-- the same answers in the same order with the same status. The run is cut where the
-- machine itself changed over. Up to there it is the keeping search and after it the
-- repeating one, and CA14G's `changing` joins them. The change comes at the first limit
-- that leaves more choices than the threshold.
module CA17C.Agreement where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine as F using (onto; length)
open import CA11F.Work using (cost; total; +-assoc; +-mono)
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Counts using (last-limit; kept-work; repeated-work; keeping-costs)
open import CA14G.Rounds using (Empty; module Kept; module Repeated; expected; kept-from; again-from; changing; repeating-is; same-rounds)
  renaming (keeping to keeping-rounds; repeating to repeating-rounds)
open import CA17C.Switch

private variable
  S A : Set

------------------------------------------------------------------------
-- The test

exceeds-more : {B : Set} (m : Nat) (ws : List B) → exceeds m ws ≡ true → suc m ≤ length ws
exceeds-more m       []       ()
exceeds-more zero    (_ ∷ _)  e = tt
exceeds-more (suc m) (_ ∷ ws) e = exceeds-more m ws e

exceeds-less : {B : Set} (m : Nat) (ws : List B) → exceeds m ws ≡ false → length ws ≤ m
exceeds-less m       []       e = tt
exceeds-less zero    (_ ∷ _)  ()
exceeds-less (suc m) (_ ∷ ws) e = exceeds-less m ws e

length-onto : {B : Set} (ws us : List B) → length (onto ws us) ≡ length ws + length us
length-onto []       us = refl
length-onto (w ∷ ws) us = trans (length-onto ws (w ∷ us)) (+-suc (length ws) (length us))
  where
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

+-zero : (m : Nat) → m + 0 ≡ m
+-zero zero    = refl
+-zero (suc m) = cong suc (+-zero m)

length-turned : {B : Set} (ws : List B) → length (onto ws []) ≡ length ws
length-turned ws = trans (length-onto ws []) (+-zero (length ws))

------------------------------------------------------------------------
-- After the end nothing is new

private
  none : (ws : List (Waiting A)) → Keep.finished ws ≡ exhausted → ws ≡ []
  none []      e = refl
  none (_ ∷ _) ()

module _ (δ : Decisions) (t : Tree A) (n : Nat) (e : status (search n δ t) ≡ exhausted) where

  private
    nothing-waits : defer n δ t ≡ []
    nothing-waits = none (defer n δ t) (trans (same-status n δ t) e)

  no-band : band n 0 δ t ≡ []
  no-band = trans (sym (below n 0 δ t)) (cong (λ ws → found (sides 0 ws)) nothing-waits)

  still-exhausted : status (search (n + 1) δ t) ≡ exhausted
  still-exhausted = trans (sym (same-status (n + 1) δ t)) (cong Keep.finished (trans (sym (deeper n 0 δ t)) (cong (λ ws → left-by (sides 0 ws)) nothing-waits)))

------------------------------------------------------------------------
-- Whole rounds

module _ (build : S → Tree A) (δ : Decisions) where

  -- The transitions left in this round
  pending : State S A → Nat
  pending (state n x (keeping σ))   = total (Keep.now σ)
  pending (state n x (repeating σ)) = Repeated.totalᴬ (Again.frontier σ)

  finish : State S A → State S A
  finish s = resume build δ (pending s) s

  -- Each round is run to its end, and its answers are taken out.
  rounds : Nat → Nat → State S A → List (Outcome A)
  rounds θ zero    s = []
  rounds θ (suc m) s = outcome (fst (collect build δ (finish s))) (status-of build δ (finish s)) ∷ rounds θ m (next build δ θ (snd (collect build δ (finish s))))

  -- And all the transitions that this takes
  work : Nat → Nat → State S A → Nat
  work θ zero    s = 0
  work θ (suc m) s = pending s + work θ m (next build δ θ (snd (collect build δ (finish s))))

  ones : Nat → List Nat
  ones zero    = []
  ones (suc m) = 0 ∷ ones m

  module _ (x : S) (θ : Nat) where
    private
      t : Tree A
      t = build x

    -- The history: j rounds more were kept from limit n on, since at the end of each round
    -- before them no more than θ choices waited; then, if k rounds are left, more did.
    Quiet : (n j : Nat) → Set
    Quiet n zero    = ⊤
    Quiet n (suc j) = (length (defer n δ t) ≤ θ) × Quiet (n + 1) j

    Crossed : (n k : Nat) → Set
    Crossed n zero    = ⊤
    Crossed n (suc k) = suc θ ≤ length (defer n δ t)

    record Split (n m : Nat) (run : List (Outcome A)) (spent : Nat) (σ : Keep.State A) : Set where
      constructor split
      field
        kept repeated : Nat
        all-rounds    : kept + repeated ≡ m
        quiet         : Quiet n kept
        crossed       : Crossed (last-limit n (ones kept)) repeated
        parts         : run ≡ kept-from δ t σ (ones kept) ++ again-from δ t (last-limit n (ones kept)) (ones repeated)
        costs         : spent ≤ kept-work δ t n (ones kept) + repeated-work δ t (last-limit n (ones kept)) (ones repeated)
    open Split public

    private
      _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
      refl ∷≡ refl = refl

      outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
      outcome≡ refl refl = refl

      status≡ : {o u : Outcome A} → o ≡ u → status o ≡ status u
      status≡ = cong status

      root : Nat → Again.State A
      root n = Again.restart n 0 δ t

      next-again : (n : Nat) → Repeated.reported (Again.resume (cost (n + 1) δ t) (root n)) ≡ outcome (band n 0 δ t) (status (search (n + 1) δ t))
      next-again n = Repeated.next-round n 0 (cost (n + 1) δ t) δ t
        (Repeated.drains (cost (n + 1) δ t) (root n) (subst (_≤ cost (n + 1) δ t) (sym (+-zero (cost (n + 1) δ t))) (≤-refl (cost (n + 1) δ t))))

      again-is : (n m : Nat) → again-from δ t n (ones m) ≡ expected δ t n (ones m)
      again-is n zero    = refl
      again-is n (suc m) = next-again n ∷≡ again-is (n + 1) m

      -- Rounds that begin at the root, from any completed one
      module _ where
        mutual
          from-root : (n m : Nat) → rounds θ m (turn build δ true n x [] []) ≡ expected δ t n (ones m)
          from-root n zero    = refl
          from-root n (suc m) = this ∷≡ after ρ d (sym (status≡ this))
            where
            q = Repeated.totalᴬ (Again.frontier (root n))
            ρ = Again.resume q (root n)
            d = Repeated.drains q (root n) (≤-refl q)
            this : Repeated.reported ρ ≡ outcome (band n 0 δ t) (status (search (n + 1) δ t))
            this = Repeated.next-round n 0 q δ t d
            after : (ρ : Again.State A) → Empty (Again.frontier ρ) → status (search (n + 1) δ t) ≡ Again.seen ρ
                  → rounds θ m (next build δ θ (snd (collect build δ (state (n + 1) x (repeating ρ))))) ≡ expected δ t (n + 1) (ones m)
            after (Again.state vs exhausted []) d e = at-end (n + 1) m e
            after (Again.state vs cut [])       d e = from-root (n + 1) m

          root-work : (n m : Nat) → work θ m (turn build δ true n x [] []) ≤ repeated-work δ t n (ones m)
          root-work n zero    = tt
          root-work n (suc m) = +-mono q (work θ m (next build δ θ (snd (collect build δ (state (n + 1) x (repeating ρ)))))) (cost (n + 1) δ t) _
                                  (subst (_≤ cost (n + 1) δ t) (sym (+-zero (cost (n + 1) δ t))) (≤-refl (cost (n + 1) δ t))) (after ρ d)
            where
            q = Repeated.totalᴬ (Again.frontier (root n))
            ρ = Again.resume q (root n)
            d = Repeated.drains q (root n) (≤-refl q)
            after : (ρ : Again.State A) → Empty (Again.frontier ρ) → work θ m (next build δ θ (snd (collect build δ (state (n + 1) x (repeating ρ))))) ≤ repeated-work δ t (n + 1) (ones m)
            after (Again.state vs exhausted []) d = subst (_≤ repeated-work δ t (n + 1) (ones m)) (sym (idle (n + 1 + 1) m)) tt
            after (Again.state vs cut [])       d = root-work (n + 1) m

          -- After the end no transition is made.
          idle : (n m : Nat) → work θ m (state n x (repeating (Again.state [] exhausted []))) ≡ 0
          idle n zero    = refl
          idle n (suc m) = idle (n + 1) m

          at-end : (n m : Nat) → status (search n δ t) ≡ exhausted → rounds θ m (state (n + 1) x (repeating (Again.state [] exhausted []))) ≡ expected δ t n (ones m)
          at-end n zero    e = refl
          at-end n (suc m) e = outcome≡ (sym (no-band δ t n e)) (sym (still-exhausted δ t n e)) ∷≡ at-end (n + 1) m (still-exhausted δ t n e)

    -- After a round that was kept
    splits : (n m : Nat) (k : List (F.Item A)) (ws : List (Waiting A)) → Kept.Over δ t n (Keep.state [] k ws)
           → Split n m (rounds θ m (next build δ θ (state n x (keeping (Keep.state [] k ws))))) (work θ m (next build δ θ (state n x (keeping (Keep.state [] k ws))))) (Keep.state [] k ws)
    splits n zero    [] ws o = split 0 0 refl tt tt refl tt
    splits n (suc m) [] ws o = by (exceeds θ ws) refl
      where
      waiting≡ : length ws ≡ length (defer n δ t)
      waiting≡ = trans (sym (length-turned ws)) (cong length (snd o))
      by : (b : Bool) → exceeds θ ws ≡ b → Split n (suc m) (rounds θ (suc m) (turn build δ b n x [] ws)) (work θ (suc m) (turn build δ b n x [] ws)) (Keep.state [] [] ws)
      by true  e = split 0 (suc m) refl tt (subst (suc θ ≤_) waiting≡ (exceeds-more θ ws e)) (trans (from-root n (suc m)) (sym (again-is n (suc m)))) (root-work n (suc m))
      by false e = split (suc (kept r)) (repeated r) (cong suc (all-rounds r)) (subst (_≤ θ) waiting≡ (exceeds-less θ ws e) , quiet r) (crossed r) (cong (_ ∷_) (parts r)) (more (costs r))
        where
        σ = Keep.raise 0 (Keep.state [] [] ws)
        q = total (Keep.now σ)
        ρ = Keep.resume q σ
        r = splits (n + 1) m (Keep.now ρ) (Keep.later ρ) (Kept.next-over δ t n 0 q (Keep.state [] [] ws) o (Kept.drains q σ (≤-refl q)))
        kw = kept-work δ t (n + 1) (ones (kept r))
        rw = repeated-work δ t (last-limit (n + 1) (ones (kept r))) (ones (repeated r))
        q≡ : q ≡ total (sides 0 (defer n δ t))
        q≡ = cong total (Kept.raised-now δ t n 0 (Keep.state [] [] ws) o)
        more : {w : Nat} → w ≤ kw + rw → q + w ≤ (total (sides 0 (defer n δ t)) + kw) + rw
        more {w} h = subst (q + w ≤_) (trans (cong (λ p → p + (kw + rw)) q≡) (sym (+-assoc (total (sides 0 (defer n δ t))) kw rw))) (+-mono q w q (kw + rw) (≤-refl q) h)

    ----------------------------------------------------------------------
    -- A whole run: the first round with limit n, and m more

    record Whole (n m : Nat) : Set where
      constructor whole
      field
        kept repeated : Nat
        all-rounds    : kept + repeated ≡ m
        quiet         : Quiet n kept
        crossed       : Crossed (last-limit n (ones kept)) repeated
        parts         : rounds θ (suc m) (start build δ n x) ≡ keeping-rounds δ t n (ones kept) ++ again-from δ t (last-limit n (ones kept)) (ones repeated)
        costs         : work θ (suc m) (start build δ n x) ≤ cost (last-limit n (ones kept)) δ t + repeated-work δ t (last-limit n (ones kept)) (ones repeated)

    whole-run : (n m : Nat) → Whole n m
    whole-run n m = subst Fact (+-zero (cost n δ t)) with-any (Kept.drains (cost n δ t) (Keep.start n δ t) enough)
      where
      enough : cost n δ t + 0 ≤ cost n δ t
      enough = subst (_≤ cost n δ t) (sym (+-zero (cost n δ t))) (≤-refl (cost n δ t))
      Fact : Nat → Set
      Fact q = Empty (Keep.now (Keep.resume q (Keep.start n δ t))) → Whole n m
      with-any : Fact (cost n δ t + 0)
      with-any d = whole (Split.kept r) (Split.repeated r) (Split.all-rounds r) (Split.quiet r) (Split.crossed r)
        (trans (cong (_ ∷_) (Split.parts r)) (cong (λ q → outcome (fst (Keep.collect (σ q))) (Keep.finished (Keep.later (σ q))) ∷ kept-from δ t (snd (Keep.collect (σ q))) (ones (Split.kept r)) ++ later-ones) (+-zero (cost n δ t))))
        (add (Split.costs r))
        where
        σ : Nat → Keep.State A
        σ q = Keep.resume q (Keep.start n δ t)
        first = cost n δ t + 0
        ρ = σ first
        r = splits n m (Keep.now ρ) (Keep.later ρ) (Kept.first-over δ t n first d)
        later-ones = again-from δ t (last-limit n (ones (Split.kept r))) (ones (Split.repeated r))
        kw = kept-work δ t n (ones (Split.kept r))
        rw = repeated-work δ t (last-limit n (ones (Split.kept r))) (ones (Split.repeated r))
        sum : first + (kw + rw) ≡ cost (last-limit n (ones (Split.kept r))) δ t + rw
        sum = trans (cong (_+ (kw + rw)) (+-zero (cost n δ t))) (trans (sym (+-assoc (cost n δ t) kw rw)) (cong (_+ rw) (keeping-costs δ t n (ones (Split.kept r)))))
        add : {w : Nat} → w ≤ kw + rw → first + w ≤ cost (last-limit n (ones (Split.kept r))) δ t + rw
        add {w} h = subst (first + w ≤_) sum (+-mono first w first (kw + rw) (≤-refl first) h)

    private
      ones-++ : (j k : Nat) → ones j ++ ones k ≡ ones (j + k)
      ones-++ zero    k = refl
      ones-++ (suc j) k = cong (0 ∷_) (ones-++ j k)

    -- Whatever the threshold, the answers and the status of every round.
    same-as-repeating : (n m : Nat) → rounds θ (suc m) (start build δ n x) ≡ repeating-rounds δ t n (ones m)
    same-as-repeating n m = trans (Whole.parts w) (trans (changing δ t n (ones (Whole.kept w)) (ones (Whole.repeated w)))
      (cong (repeating-rounds δ t n) (trans (ones-++ (Whole.kept w) (Whole.repeated w)) (cong ones (Whole.all-rounds w)))))
      where w = whole-run n m

    same-as-keeping : (n m : Nat) → rounds θ (suc m) (start build δ n x) ≡ keeping-rounds δ t n (ones m)
    same-as-keeping n m = trans (same-as-repeating n m) (sym (same-rounds δ t n (ones m)))

    as-expected : (n m : Nat) → rounds θ (suc m) (start build δ n x) ≡ search n δ t ∷ expected δ t n (ones m)
    as-expected n m = trans (same-as-repeating n m) (repeating-is δ t n (ones m))
