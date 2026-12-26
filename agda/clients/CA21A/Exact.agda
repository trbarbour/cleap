{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21A, what holds of the counted request with either store, for every tree, session
-- and request. Without its number it is CA11J's `more-in` (`same-reply-in`), and its number
-- is CA20K's `used-in` (`same-count-in`). Both carry over to any list of requests, and the
-- numbers add up (`adds-up-in`).
--
-- From corresponding beginnings the two stores report the same numbers: for a history
-- (`same-numbers`), and for each request after it (`same-next`). So CA19J's checkpoint can be
-- read off the replies of either (`noted-in-is`).
module CA21A.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA14G.Machine using (module Keep)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA19J.Marks using (Checkpoint; from-limit_after_; _having-spent_; checkpoint)
open import CA19J.Runs using (spent)
open import CA20I.Counting using (Reply; reply; more-counted; uncounted; transitions)
open import CA20I.Exact using (same-reply; same-count)
open import CA20K.Stores using (countᶜ; used-in; spent-in; checkpoint-in; one-checkpoint) renaming (same-count to same-spent)
open import CA21A.Counting
import CA17D.Machine as C

private variable
  A : Set

------------------------------------------------------------------------
-- One request

private
  same-search : (k q : Nat) (s : C.Search A) → stoppedᶜ (ask-countedᶜ k q s) ≡ C.ask by-one k q s
  same-search zero    q       s                                                = refl
  same-search (suc k) zero    s                                                = refl
  same-search (suc k) (suc q) (C.search′ g (C.state vs [] []))                 = refl
  same-search (suc k) (suc q) (C.search′ g (C.state vs [] (_ ∷ _)))            = same-search (suc k) q _
  same-search (suc k) (suc q) (C.search′ g (C.state vs (C.item n t x ∷ p) ws)) = same-search (Keep.still x k) q _

  -- What is left of the quota and what CA20K counts are the whole quota.
  shared-out : (k q : Nat) (s : C.Search A) → countᶜ k q s + restᶜ (ask-countedᶜ k q s) ≡ q
  shared-out zero    q       s                                                = refl
  shared-out (suc k) zero    s                                                = refl
  shared-out (suc k) (suc q) (C.search′ g (C.state vs [] []))                 = refl
  shared-out (suc k) (suc q) (C.search′ g (C.state vs [] (_ ∷ _)))            = cong suc (shared-out (suc k) q _)
  shared-out (suc k) (suc q) (C.search′ g (C.state vs (C.item n t x ∷ p) ws)) = cong suc (shared-out (Keep.still x k) q _)

  +-zero : (m : Nat) → m + zero ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  without : (m n : Nat) → (m + n) - n ≡ m
  without m zero    = +-zero m
  without m (suc n) = trans (cong (_- suc n) (+-suc m n)) (without m n)

  as-paused : (q : Nat) (r : Stoppedᶜ A) → uncounted-in (counted-fromᶜ q r) ≡ pausedᶜ (stoppedᶜ r)
  as-paused q (C.search′ _ (C.state vs ps ws) with-restᶜ rest) = refl

opaque
  unfolding more-countedᶜ moreᶜ

  same-replyᶜ : (r : Request) (x : Sessionᶜ A) → uncounted-in (more-countedᶜ r x) ≡ moreᶜ r x
  same-replyᶜ (k answers-within q) x = trans (as-paused q (ask-countedᶜ k q (resumedᶜ x))) (cong pausedᶜ (same-search k q (resumedᶜ x)))

  same-countᶜ : (r : Request) (x : Sessionᶜ A) → transitions-in (more-countedᶜ r x) ≡ used-in compressed r x
  same-countᶜ (k answers-within q) x = trans (cong (_- rest) (sym (shared-out k q (resumedᶜ x)))) (without (countᶜ k q (resumedᶜ x)) rest)
    where
    rest : Nat
    rest = restᶜ (ask-countedᶜ k q (resumedᶜ x))

opaque
  unfolding from-list

  list-reply : (r : Reply A) → uncounted-in (from-list r) ≡ uncounted r
  list-reply (reply vs s n) = refl
  list-count : (r : Reply A) → transitions-in (from-list r) ≡ transitions r
  list-count (reply vs s n) = refl

same-reply-in : (h : Keeping) (r : Request) (x : SessionIn h A) → uncounted-in (more-counted-in h r x) ≡ more-in h r x
same-reply-in list       r x = trans (list-reply (more-counted r x)) (same-reply r x)
same-reply-in compressed r x = same-replyᶜ r x

same-count-in : (h : Keeping) (r : Request) (x : SessionIn h A) → transitions-in (more-counted-in h r x) ≡ used-in h r x
same-count-in list       r x = trans (list-count (more-counted r x)) (same-count r x)
same-count-in compressed r x = same-countᶜ r x

------------------------------------------------------------------------
-- Any requests

module _ (h : Keeping) where

  same-replies-in : (rs : List Request) (x : SessionIn h A) → uncounted-in (serve-counted-in h rs x) ≡ serve-in h rs x
  same-replies-in         []       x = refl
  same-replies-in {A = A} (r ∷ rs) x = on (more-counted-in h r x) (more-in h r x) (same-reply-in h r x)
    where
    on : (a : ReplyIn h A) (b : List A × SessionIn h A) → uncounted-in a ≡ b → uncounted-in (serve-counted-in-on h rs a) ≡ CA11J.RoundsStores.serve-on h rs b
    on (reply-in vs y n) .(vs , y) refl = cong (λ m → (vs ++ fst m) , snd m) (same-replies-in rs y)

  same-total-in : (rs : List Request) (x : SessionIn h A) → transitions-in (serve-counted-in h rs x) ≡ spent-in h rs x
  same-total-in []       x = refl
  same-total-in (r ∷ rs) x = trans (cong (transitions-in (more-counted-in h r x) +_) (same-total-in rs (left-in (more-counted-in h r x))))
    (trans (cong (_+ spent-in h rs (left-in (more-counted-in h r x))) (same-count-in h r x)) (cong (λ m → used-in h r x + spent-in h rs (snd m)) (same-reply-in h r x)))

  -- A history and what follows it.
  adds-up-in : (rs qs : List Request) (x : SessionIn h A)
             → transitions-in (serve-counted-in h (rs ++ qs) x) ≡ transitions-in (serve-counted-in h rs x) + transitions-in (serve-counted-in h qs (left-in (serve-counted-in h rs x)))
  adds-up-in []       qs x = refl
  adds-up-in (r ∷ rs) qs x = trans (cong (transitions-in (more-counted-in h r x) +_) (adds-up-in rs qs (left-in (more-counted-in h r x))))
    (sym (assoc (transitions-in (more-counted-in h r x)) (transitions-in (serve-counted-in h rs (left-in (more-counted-in h r x)))) _))
    where
    assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    assoc zero    b c = refl
    assoc (suc a) b c = cong suc (assoc a b c)

------------------------------------------------------------------------
-- From the public beginnings: the same numbers whichever store counts

module _ (first : Nat) (t : Tree A) where

  private
    all-of : (h : Keeping) → List Request → Nat
    all-of h rs = transitions-in (serve-counted-in h rs (by-rounds-in h first t))

    -- What the request r reports after the history rs.
    next-of : (h : Keeping) → List Request → Request → Nat
    next-of h rs r = transitions-in (more-counted-in h r (left-in (serve-counted-in h rs (by-rounds-in h first t))))

    cancel : (a : Nat) {b c : Nat} → a + b ≡ a + c → b ≡ c
    cancel zero    e = e
    cancel (suc a) e = cancel a (cong less e)
      where
      less : Nat → Nat
      less zero    = zero
      less (suc n) = n

    alone : (h : Keeping) (rs : List Request) (r : Request) → all-of h (rs ++ r ∷ []) ≡ all-of h rs + next-of h rs r
    alone h rs r = trans (adds-up-in h rs (r ∷ []) (by-rounds-in h first t)) (cong (all-of h rs +_) (+-zero (next-of h rs r)))

  same-numbers : (h : Keeping) (rs : List Request) → transitions-in (serve-counted-in h rs (by-rounds-in h first t)) ≡ spent rs (by-rounds first t)
  same-numbers h rs = trans (same-total-in h rs (by-rounds-in h first t)) (same-spent h first t rs)

  same-next : (h h′ : Keeping) (rs : List Request) (r : Request)
            → transitions-in (more-counted-in h  r (left-in (serve-counted-in h  rs (by-rounds-in h  first t))))
            ≡ transitions-in (more-counted-in h′ r (left-in (serve-counted-in h′ rs (by-rounds-in h′ first t))))
  same-next h h′ rs r = cancel (all-of h rs) (trans (sym (alone h rs r)) (trans (same-numbers h (rs ++ r ∷ []))
    (trans (sym (same-numbers h′ (rs ++ r ∷ []))) (trans (alone h′ rs r) (cong (_+ next-of h′ rs r) (trans (same-numbers h′ rs) (sym (same-numbers h rs))))))))

  -- CA19J's checkpoint, from the replies alone. CA20K says that either store can replay it.
  noted-in : (h : Keeping) → List Request → Checkpoint t
  noted-in h rs = note (serve-counted-in h rs (by-rounds-in h first t))
    where
    note : ReplyIn h A → Checkpoint t
    note (reply-in vs _ n) = from-limit first after length vs having-spent n

  noted-in-is : (h : Keeping) (rs : List Request) → noted-in h rs ≡ checkpoint first t rs
  noted-in-is h rs = trans (pair (cong (λ m → length (fst m)) (same-replies-in h rs (by-rounds-in h first t))) (same-total-in h rs (by-rounds-in h first t))) (one-checkpoint h first t rs)
    where
    pair : {a b c d : Nat} → a ≡ b → c ≡ d → _≡_ {A = Checkpoint t} (from-limit first after a having-spent c) (from-limit first after b having-spent d)
    pair refl refl = refl
