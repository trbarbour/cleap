{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22B, going on with a query from a text. The names of CA22B.Header get their
-- generated programs here (CA10F, CA11H). An admitted number goes to CA20J's `resume`,
-- which refuses it if the whole search is shorter.
--
-- Three questions about a number are kept apart:
--
--   identity     is the text for the query that the caller names, in this order and version?
--                `admit` decides it, before any search (`before-search`)
--   range        does a search of that query have so many transitions?
--                `resume` decides it, by the search (`in-range`, `out-of-range`)
--   provenance   is it the number that THIS client reached? Nobody can tell from the text
--                (`no-judge`), since every number in range is that of some history
module CA22B.Reopen where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10F.Workload using (chain) renaming (tree to family-tree)
open import CA11H.Workload using (tied; loose) renaming (tree to coin-tree)
open import CA11J.Rounds
open import CA19J.Runs using (spent)
open import CA20J.Checkpoint
open import CA22B.Text
open import CA22B.Header
open import CA22B.Right

Answer : Query → Set
Answer (up-to _)       = Nat
Answer (payment _ _ _) = Nat × Nat
Answer (redrawn _ _ _) = Nat × Nat

tree : (q : Query) → Tree (Answer q)
tree (up-to n)       = family-tree chain n
tree (payment t b c) = coin-tree tied t b c
tree (redrawn t b c) = coin-tree loose t b c

data Opened (A : Set) : Set where
  refused      : Refusal → Opened A                  -- by the text and the caller's query alone
  out-of-range : Opened A                            -- by the search
  going-on     : List A × Session A → Opened A       -- the answers so far, and the session

ranged : {A : Set} → Maybe (List A × Session A) → Opened A
ranged nothing  = out-of-range
ranged (just r) = going-on r

-- For any meaning of the names, so that `before-search` can say what doesn't depend on it.
module For (tree : (q : Query) → Tree (Answer q)) where

  from : (q : Query) → Admitted → Opened (Answer q)
  from q (refused r)    = refused r
  from q (admitted f T) = ranged (resume {first = f} {t = tree q} (having-spent T))

  reopen : (limit : Nat) (q : Query) → List Symbol → Opened (Answer q)
  reopen limit q text = from q (admit limit q text)

open For tree public

------------------------------------------------------------------------
-- Identity

-- A refused text is refused for all trees at once: none is looked at.
before-search : (limit : Nat) (q : Query) (text : List Symbol) (r : Refusal) → admit limit q text ≡ refused r
              → (other : (q : Query) → Tree (Answer q)) → For.reopen other limit q text ≡ refused r
before-search limit q text r e other = cong (For.from other q) e

------------------------------------------------------------------------
-- What was stored comes back

stored : (limit : Nat) (q : Query) (first : Nat) (rs : List Request) → within limit (save q first (spent rs (by-rounds first (tree q)))) ≡ true
       → reopen limit q (save q first (spent rs (by-rounds first (tree q)))) ≡ going-on (serve rs (by-rounds first (tree q)))
stored limit q first rs s = trans (cong (from q) (own limit q first _ s)) (cong ranged (resumed-history first (tree q) rs))

------------------------------------------------------------------------
-- Range

in-range : (limit : Nat) (q : Query) (first T : Nat) → within limit (save q first T) ≡ true → T ≤ all-of-it first (tree q)
         → reopen limit q (save q first T) ≡ going-on (replay-all {first = first} {t = tree q} (having-spent T))
in-range limit q first T s p = trans (cong (from q) (own limit q first T s)) (cong ranged (resumed-real first (tree q) T p))

beyond : (limit : Nat) (q : Query) (first T : Nat) → within limit (save q first T) ≡ true → suc (all-of-it first (tree q)) ≤ T
       → reopen limit q (save q first T) ≡ out-of-range
beyond limit q first T s p = trans (cong (from q) (own limit q first T s)) (cong ranged (fst (refused-other first (tree q) T p)))

-- Whatever text is accepted, it is one that a history of the caller's own query has.
Of-a-history : (q : Query) → List Symbol → Set
Of-a-history q text = Σ Nat λ first → Σ (List Request) λ rs → text ≡ save q first (spent rs (by-rounds first (tree q)))

accepted-is : (limit : Nat) (q : Query) (text : List Symbol) {r : List (Answer q) × Session (Answer q)} → reopen limit q text ≡ going-on r → Of-a-history q text
accepted-is limit q text {r} e = by (admit limit q text) refl
  where
  no : {A : Set} {why : Refusal} {r : List A × Session A} → refused why ≡ going-on r → ⊥
  no ()
  no′ : {A : Set} {r : List A × Session A} → out-of-range ≡ going-on r → ⊥
  no′ ()
  compared : (m n : Nat) → (m ≤ n) ⊎ (suc n ≤ m)
  compared zero    n       = inl tt
  compared (suc m) zero    = inr tt
  compared (suc m) (suc n) = compared m n
  by : (a : Admitted) → admit limit q text ≡ a → Of-a-history q text
  by (refused why)      a = ⊥-elim (no (trans (sym (cong (from q) a)) e))
  by (admitted first T) a = ranged-by (compared T (all-of-it first (tree q)))
    where
    ranged-by : (T ≤ all-of-it first (tree q)) ⊎ (suc (all-of-it first (tree q)) ≤ T) → Of-a-history q text
    ranged-by (inl p) = first , (probe T , trans (only-own limit q text a) (cong (save q first) (sym (real first (tree q) T p))))
    ranged-by (inr p) = ⊥-elim (no′ (trans (sym (cong ranged (fst (refused-other first (tree q) T p)))) (trans (sym (cong (from q) a)) e)))

------------------------------------------------------------------------
-- Provenance

-- Whoever takes the text of every history takes every number in range, also one that was
-- changed on the way. This holds for each judge that sees the query and the text.
no-judge : (q : Query) (judge : List Symbol → Bool)
         → ((first : Nat) (rs : List Request) → judge (save q first (spent rs (by-rounds first (tree q)))) ≡ true)
         → (first T : Nat) → T ≤ all-of-it first (tree q) → judge (save q first T) ≡ true
no-judge q judge fair first T p = trans (cong (λ T → judge (save q first T)) (sym (real first (tree q) T p))) (fair first (probe T))
