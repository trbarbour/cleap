{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20I, what holds of the counted request, for every tree, session and request.
-- Without its number it is CA11J's `more` (`same-reply`), and its number is CA19J's
-- `used-by` (`same-count`). Both carry over to any list of requests, and the numbers add up
-- (`adds-up`). Each transition counted had something to do (`none-idle`).
--
-- So the number that CA19J's checkpoint needs can be read off the replies (`noted-is`).
module CA20I.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA14G.Machine using (item; module Keep)
open import CA14G.Demand using (Asked; asked; ask-is; used; ticks)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA19J.Marks using (Checkpoint; from-limit_after_; _having-spent_; checkpoint; replay-all; restored)
open import CA19J.Runs using (used-by; spent; stepped)
open import CA20I.Counting
open Keep using (Search; search′; state; still; advance; opened; ask)

private variable
  A : Set

------------------------------------------------------------------------
-- One request

private
  same-search : (k q : Nat) (s : Search A) → stopped (ask-counted k q s) ≡ ask by-one k q s
  same-search zero    q       s                                          = refl
  same-search (suc k) zero    s                                          = refl
  same-search (suc k) (suc q) (search′ g (state vs [] []))               = refl
  same-search (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))       = same-search (suc k) q _
  same-search (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws)) = same-search (still t k) q _

  -- What is left of the quota and what the specification used are the whole quota.
  shared-out : (k q : Nat) (s : Search A) → used (ask-is by-one k q s) + unspent (ask-counted k q s) ≡ q
  shared-out zero    q       s                            = refl
  shared-out (suc k) zero    s                            = refl
  shared-out (suc k) (suc q) (search′ g (state vs [] [])) = refl
  shared-out (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))
    with ask-is by-one (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])) | shared-out (suc k) q (search′ (by-one g) (state vs (opened g ws []) []))
  ... | asked u w a (inl _) | e = cong suc e
  ... | asked u w a (inr _) | e = cong suc e
  shared-out (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws))
    with ask-is by-one (still t k) q (search′ g (advance vs ws n δ t p)) | shared-out (still t k) q (search′ g (advance vs ws n δ t p))
  ... | asked u w a (inl _) | e = cong suc e
  ... | asked u w a (inr _) | e = cong suc e

  without : (m n : Nat) → (m + n) - n ≡ m
  without m       zero    = plus-zero m
    where
    plus-zero : (m : Nat) → m + zero ≡ m
    plus-zero zero    = refl
    plus-zero (suc m) = cong suc (plus-zero m)
  without zero    (suc n) = without zero n
  without (suc m) (suc n) = trans (cong (_- n) (plus-suc m n)) (without (suc m) n)
    where
    plus-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    plus-suc zero    n = refl
    plus-suc (suc m) n = cong suc (plus-suc m n)

  as-paused : (q : Nat) (r : Stopped A) → uncounted (counted-from q r) ≡ paused (stopped r)
  as-paused q (search′ _ (state vs ps ws) with-unspent rest) = refl

opaque
  unfolding more-counted

  same-reply : (r : Request) (s : Session A) → uncounted (more-counted r s) ≡ more r s
  same-reply (k answers-within q) s =
    trans (as-paused q (ask-counted k q (resumed s))) (trans (cong paused (same-search k q (resumed s))) (sym (more-is k q s)))

  same-count : (r : Request) (s : Session A) → transitions (more-counted r s) ≡ used-by r s
  same-count (k answers-within q) s =
    trans (cong (_- rest) (sym (shared-out k q (resumed s)))) (without (used-by (k answers-within q) s) rest)
    where
    rest : Nat
    rest = unspent (ask-counted k q (resumed s))

------------------------------------------------------------------------
-- Any requests

same-replies : (rs : List Request) (s : Session A) → uncounted (serve-counted rs s) ≡ serve rs s
same-replies []       s = refl
same-replies (r ∷ rs) s = on (more-counted r s) (more r s) (same-reply r s)
  where
  on : (a : Reply _) (b : List _ × Session _) → uncounted a ≡ b → uncounted (serve-counted-on rs a) ≡ serve-on rs b
  on (reply vs s′ n) .(vs , s′) refl = cong (λ r → (vs ++ fst r) , snd r) (same-replies rs s′)

same-left : (rs : List Request) (s : Session A) → left-over (serve-counted rs s) ≡ snd (serve rs s)
same-left rs s = cong snd (same-replies rs s)

same-total : (rs : List Request) (s : Session A) → transitions (serve-counted rs s) ≡ spent rs s
same-total []       s = refl
same-total (r ∷ rs) s = trans (cong (transitions (more-counted r s) +_) (same-total rs (left-over (more-counted r s))))
  (trans (cong (_+ spent rs (left-over (more-counted r s))) (same-count r s)) (cong (λ a → used-by r s + spent rs (snd a)) (same-reply r s)))

-- A history and what follows it.
adds-up : (rs qs : List Request) (s : Session A)
        → transitions (serve-counted (rs ++ qs) s) ≡ transitions (serve-counted rs s) + transitions (serve-counted qs (left-over (serve-counted rs s)))
adds-up []       qs s = refl
adds-up (r ∷ rs) qs s =
  trans (cong (transitions (more-counted r s) +_) (adds-up rs qs (left-over (more-counted r s))))
    (sym (assoc (transitions (more-counted r s)) (transitions (serve-counted rs (left-over (more-counted r s)))) _))
  where
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

------------------------------------------------------------------------
-- Every transition counted is one that the search made: something was left before it.
-- The specification's `ticks` also allows idle ones, which change nothing.

private
  ready : Search A → Status
  ready s = state-of (snd (paused s))

  busy : (k q : Nat) (s : Search A) (T : Nat) → suc T ≤ used (ask-is by-one k q s) → ready (ticks by-one T s) ≡ cut
  busy zero    q       s                            T ()
  busy (suc k) zero    s                            T ()
  busy (suc k) (suc q) (search′ g (state vs [] [])) T ()
  busy (suc k) (suc q) (search′ g (state vs [] (_ ∷ _)))              zero    p = refl
  busy (suc k) (suc q) (search′ g (state vs (item n δ t ∷ ps) ws))    zero    p = refl
  busy (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _))) (suc T) p
    with ask-is by-one (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])) | busy (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])) T
  ... | asked u w a (inl _) | so = so p
  ... | asked u w a (inr _) | so = so p
  busy (suc k) (suc q) (search′ g (state vs (item n δ t ∷ ps) ws)) (suc T) p
    with ask-is by-one (still t k) q (search′ g (advance vs ws n δ t ps)) | busy (still t k) q (search′ g (advance vs ws n δ t ps)) T
  ... | asked u w a (inl _) | so = so p
  ... | asked u w a (inr _) | so = so p

none-idle : (r : Request) (s : Session A) (T : Nat) → suc T ≤ transitions (more-counted r s) → state-of (snd (stepped T s)) ≡ cut
none-idle r@(k answers-within q) s T p = busy k q (resumed s) T (along (same-count r s) p)
  where
  along : {a b : Nat} → a ≡ b → suc T ≤ a → suc T ≤ b
  along refl p = p

------------------------------------------------------------------------
-- CA19J's checkpoint, from the replies alone

module _ (first : Nat) (t : Tree A) (rs : List Request) where

  -- Three numbers: one is the client's own, and two are in the replies.
  noted : Checkpoint t
  noted = note (serve-counted rs (by-rounds first t))
    where
    note : Reply A → Checkpoint t
    note (reply vs _ n) = from-limit first after length vs having-spent n

  noted-is : noted ≡ checkpoint first t rs
  noted-is = pair (cong (λ r → length (fst r)) (same-replies rs (by-rounds first t))) (same-total rs (by-rounds first t))
    where
    pair : {a b c d : Nat} → a ≡ b → c ≡ d → _≡_ {A = Checkpoint t} (from-limit first after a having-spent c) (from-limit first after b having-spent d)
    pair refl refl = refl

  -- One request restores what the client had.
  noted-restores : replay-all noted ≡ uncounted (serve-counted rs (by-rounds first t))
  noted-restores = trans (cong replay-all noted-is) (trans (restored first t rs) (sym (same-replies rs (by-rounds first t))))
