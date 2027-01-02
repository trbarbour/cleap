{-# OPTIONS --safe --cubical-compatible #-}

-- The theorems for a user of CA37G.Capped, for every family, every list of budgets and every list `us` of the union.
--
--   capped-around     the length of the union is between the limits
--   capped-met        if the limits meet, both are the length. So a user can test them, and needn't look at the work
--   capped-enough     one turn with a solve for each choice of two or more members is enough, as for `unknown`
--   capped-low        the upper limit is at most 2^j
--   never-dearer      no more is solved than from `unknown`
--   never-wider       the limits lie within those from `unknown`
--   capped-pays       what is paid are the first solves of CA38G's log, no more than the budgets, and no two of them are for the same blocks (`paid-once`)
module CA37G.CappedRight where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (smaller ; smaller-fits ; smaller-greatest)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (≤-refl ; ≤-trans)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; power-of)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (Some)
open import CA37G.Capped
open import CA37G.OfBlocks using (around ; one-turn ; unknown-around)
open import CA37G.Packed using (unknown ; choices ; meet-blocks)
open import CA37G.Turns using (narrower ; not-higher)
open import CA38D.Cap using (below)
open import CA38D.Fewer using (Ahead ; level ; stopped ; ahead-turn)
open import CA38D.Universe using (union-fits ; no-higher ; is-smaller)
open import CA38G.OfBlocks public using (First-entries ; entries ; bounded ; pays ; paid-log ; paid-once)
open import CA38G.OfBlocks using (turns-pay)
open import CA38G.Turns public using (credit)

private variable
  j n : Nat

private
  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways (suc a) (suc b) l m = cong-suc (both-ways a b l m)
    where
    cong-suc : {a b : Nat} → a ≡ b → suc a ≡ suc b
    cong-suc refl = refl

  first-of : (a b : Nat) → smaller a b ≤ a
  first-of a b = fst (smaller-fits a b (smaller a b) (≤-refl (smaller a b)))

module _ {j n : Nat} (as : Family (Block j) n) where
  private
    most = total (members as)
    cap  = below j most

  capped-low : (gs : List Nat) → high (turns gs (capped as)) ≤ power-of j
  capped-low gs = after gs (capped as) (≤-trans (high (capped as)) cap (power-of j) (first-of cap _) (snd (no-higher j most)))
    where
    after : (gs : List Nat) (S : State) → high S ≤ power-of j → high (turns gs S) ≤ power-of j
    after []       S l = l
    after (g ∷ gs) S l = after gs (turn g S) (≤-trans (high (turn g S)) (high S) (power-of j) (not-higher (narrower meet-blocks g S)) l)

  private
    -- CA38D: the two are at the same place, or the one with the cap has ended.
    ahead : (gs : List Nat) → Ahead meet-blocks (turns gs (capped as)) (turns gs (unknown as))
    ahead gs = after gs (capped as) (unknown as) (level refl refl (≤-refl (low (unknown as)))
        (smaller-greatest most _ (high (capped as)) (≤-trans (high (capped as)) cap most (first-of cap _) (fst (no-higher j most))) (snd (smaller-fits cap _ (high (capped as)) (≤-refl (high (capped as)))))))
      where
      after : (gs : List Nat) (T S : State) → Ahead meet-blocks T S → Ahead meet-blocks (turns gs T) (turns gs S)
      after []       T S a = a
      after (g ∷ gs) T S a = after gs (turn g T) (turn g S) (ahead-turn meet-blocks g T S a)

  never-dearer : (gs : List Nat) → paid (turns gs (capped as)) ≤ paid (turns gs (unknown as))
  never-dearer gs = by (ahead gs)
    where
    by : {T S : State} → Ahead meet-blocks T S → paid T ≤ paid S
    by {T} (level _ q _ _) = subst (paid T ≤_) q (≤-refl (paid T))
    by     (stopped _ q)   = q

  capped-pays : (gs : List Nat) → First-entries as (credit gs) (turns gs (capped as))
  capped-pays = turns-pay as 0 cap

  module _ (us : List (Val j)) (U : Lists (Some as) us) where
    private
      above : size us ≤ cap
      above = subst (size us ≤_) (sym (is-smaller j most)) (smaller-greatest most (power-of j) (size us)
        (≤-trans (size us) (high (unknown as)) most (snd (unknown-around as us U [])) (first-of most _)) (union-fits as us U))

    capped-around : (gs : List Nat) → (low (turns gs (capped as)) ≤ size us) × (size us ≤ high (turns gs (capped as)))
    capped-around = around as us U 0 cap tt above

    capped-met : (gs : List Nat) → high (turns gs (capped as)) ≤ low (turns gs (capped as)) → (low (turns gs (capped as)) ≡ size us) × (high (turns gs (capped as)) ≡ size us)
    capped-met gs m = both-ways (low T) (size us) (fst i) (≤-trans (size us) (high T) (low T) (snd i) m)
                    , both-ways (high T) (size us) (≤-trans (high T) (low T) (size us) m (fst i)) (snd i)
      where
      T = turns gs (capped as)
      i = capped-around gs

    capped-enough : (g : Nat) → choices {j} (size (members as)) ≤ g → (low (turn g (capped as)) ≡ size us) × (high (turn g (capped as)) ≡ size us)
    capped-enough = one-turn as us U 0 cap tt above

    never-wider : (gs : List Nat) → (low (turns gs (unknown as)) ≤ low (turns gs (capped as))) × (high (turns gs (capped as)) ≤ high (turns gs (unknown as)))
    never-wider gs = by (ahead gs)
      where
      T = turns gs (capped as)
      S = turns gs (unknown as)
      t = capped-around gs
      s = unknown-around as us U gs
      by : Ahead meet-blocks T S → (low S ≤ low T) × (high T ≤ high S)
      by (level _ _ l h) = l , h
      by (stopped m _)   = ≤-trans (low S) (size us) (low T) (fst s) (≤-trans (size us) (high T) (low T) (snd t) m)
                         , ≤-trans (high T) (size us) (high S) (≤-trans (high T) (low T) (size us) m (fst t)) (snd s)
