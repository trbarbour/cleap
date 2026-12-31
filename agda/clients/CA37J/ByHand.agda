{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37J, what goes wrong if a user keeps the texts by hand and goes on from an older one, for
-- any `Queries`. The program sees only the request, so its reply is the one it would give at the
-- time of that text.
--
--   `twice`            going on two times from one text, with the same pages, shows the same rows two
--                      times, whatever the stores, limits and calls;
--   `then-double`      so with both on the screen, these rows are there two times;
--   `lost-between`     going on from a text whose page was never seen leaves out the rows of that page;
--   `equal-is-latest`  but an older text that equals the latest one is as good as it. So the owner
--                      (CA37J.Owner) has to compare texts, and nothing more.
module CA37J.ByHand where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (answers; _≤_)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown)
open import CA35I.Whole using (pages; rows; lines-in; text-in; whole)
open import CA36J.Stops
open import CA36T.Histories using (a-text-tells)
open import Saved.Opening using (Queries)

private
  tail-of : {A : Set} → List A → List A
  tail-of []       = []
  tail-of (_ ∷ xs) = xs

  same-front : {A : Set} (xs : List A) {ys zs : List A} → xs ++ ys ≡ xs ++ zs → ys ≡ zs
  same-front []       e = e
  same-front (_ ∷ xs) e = same-front xs (cong tail-of e)

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Queries Q

  goes : {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} → Kept Q q first rs os text
       → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {t : List Symbol} → text-in (went-on Q q first h limit text ws rs′) ≡ just t
       → Kept Q q first (rs ++ rs′) (os ++ lines-in (went-on Q q first h limit text ws rs′)) t
  goes k h limit ws rs′ g = let s , p = a-text-tells Q q first k h limit ws rs′ g in and-again k h limit ws rs′ s p g

  module _ {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} (k : Kept Q q first rs os text)
           (h h′ : Keeping) (limit limit′ : Nat) (ws ws′ : List Nat) (rs′ : List Request) {t t′ : List Symbol} where
    private
      one = lines-in (went-on Q q first h limit text ws rs′)
      two = lines-in (went-on Q q first h′ limit′ text ws′ rs′)

    twice : text-in (went-on Q q first h limit text ws rs′) ≡ just t → text-in (went-on Q q first h′ limit′ text ws′ rs′) ≡ just t′ → (rows two ≡ rows one) × (t′ ≡ t)
    twice g g′ = let e , (_ , i) = however-stopped Q q first (goes k h′ limit′ ws′ rs′ g′) (goes k h limit ws rs′ g)
                 in same-front (rows os) (trans (sym (rows-over os two)) (trans e (rows-over os one))) , i

    then-double : text-in (went-on Q q first h limit text ws rs′) ≡ just t → text-in (went-on Q q first h′ limit′ text ws′ rs′) ≡ just t′
                → rows ((os ++ one) ++ two) ≡ answers (whole Q q first (rs ++ rs′)) ++ rows one
    then-double g g′ = trans (rows-over (os ++ one) two) (trans (cong (rows (os ++ one) ++_) (fst (twice g g′))) (cong (_++ rows one) (fst (as-one Q q first (goes k h limit ws rs′ g)))))

  -- The page of the middle process wasn't seen, but its text was used.
  lost-between : {rs : List Request} {os : List (Shown Answer)} {text t t′ : List Symbol} → Kept Q q first rs os text
               → (h h′ : Keeping) (limit limit′ : Nat) (ws ws′ : List Nat) (rs′ rs″ : List Request)
               → (g : text-in (went-on Q q first h limit text ws rs′) ≡ just t) → text-in (went-on Q q first h′ limit′ t ws′ rs″) ≡ just t′
               → let unseen = lines-in (went-on Q q first h limit text ws rs′) ; new = lines-in (went-on Q q first h′ limit′ t ws′ rs″) in
                 answers (whole Q q first ((rs ++ rs′) ++ rs″)) ≡ (rows os ++ rows unseen) ++ rows new
  lost-between {os = os} {text} {t} k h h′ limit limit′ ws ws′ rs′ rs″ g g′ =
    trans (sym (fst (as-one Q q first (goes (goes k h limit ws rs′ g) h′ limit′ ws′ rs″ g′)))) (trans (rows-over (os ++ unseen) new) (cong (_++ rows new) (rows-over os unseen)))
    where
    unseen = lines-in (went-on Q q first h limit text ws rs′)
    new    = lines-in (went-on Q q first h′ limit′ t ws′ rs″)

  equal-is-latest : {rs : List Request} {os : List (Shown Answer)} {older latest : List Symbol} → older ≡ latest → Kept Q q first rs os latest
                  → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {t : List Symbol} → text-in (went-on Q q first h limit older ws rs′) ≡ just t
                  → Kept Q q first (rs ++ rs′) (os ++ lines-in (went-on Q q first h limit older ws rs′)) t
  equal-is-latest e k = goes (subst (Kept Q q first _ _) (sym e) k)
