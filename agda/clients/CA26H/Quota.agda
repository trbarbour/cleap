{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26H, a request with a smaller quota beside the same with a larger one, for every
-- session of both stores. There are two cases (`compared`):
--
--   enough    the smaller quota was enough: each larger one gives the same reply, with the same
--             session. There are k answers, or the search is exhausted;
--   too-few   it wasn't: fewer than k answers, the search is cut, all of the quota was spent,
--             and with each larger quota the search makes more transitions.
--
-- Both machines go by one transition at a time, so this is one induction (`Machine`) and two
-- short proofs that they are such machines.
module CA26H.Quota where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; left)
open import Agda.Builtin.Nat using (_-_)
import CA11F.Machine as F
open F using (length)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA14G.Machine using (item; module Keep)
open import CA11C.Compressed using () renaming (at to looked-up)
import CA17D.Machine as C
open import CA19J.Runs using (+-zero; +-suc)
open import CA20I.Counting using (ask-counted; stopped; unspent; counted-from; more-counted; reply; _with-unspent_)
open import CA21A.Counting

------------------------------------------------------------------------
-- A machine that makes one transition after the other

record Machine (S : Set) : Set where
  field
    run    : (k q : Nat) → S → S × Nat           -- where it stopped, and the rest of the quota
    state-now : S → Status
    got    : S → Nat                             -- answers so far
    tick   : S → S
    left   : S → Nat → Nat                       -- still wanted after a transition, of k + 1
    none   : (q : Nat) (s : S) → run 0 q s ≡ (s , q)
    spent  : (k : Nat) (s : S) → run (suc k) 0 s ≡ (s , 0)
    over   : (k q : Nat) (s : S) → state-now s ≡ exhausted → run (suc k) (suc q) s ≡ (s , suc q)
    goes   : (k q : Nat) (s : S) → state-now s ≡ cut → run (suc k) (suc q) s ≡ run (left s k) q (tick s)
    counts : (k : Nat) (s : S) → state-now s ≡ cut → got (tick s) + left s k ≡ got s + suc k

module _ {S : Set} (M : Machine S) where
  open Machine M

  -- r is the result with the quota q, and f d the one with q + d. K are all answers wanted.
  data Out (r : S × Nat) (f : Nat → S × Nat) (K : Nat) : Set where
    whole : ((d : Nat) → f d ≡ (fst r , snd r + d)) → ((got (fst r) ≡ K) ⊎ (state-now (fst r) ≡ exhausted)) → Out r f K
    short : state-now (fst r) ≡ cut → suc (got (fst r)) ≤ K → snd r ≡ 0 → ((d : Nat) → snd (f (suc d)) ≤ d) → Out r f K

  private
    known : (s : S) → (state-now s ≡ exhausted) ⊎ (state-now s ≡ cut)
    known s with state-now s
    ... | exhausted = inl refl
    ... | cut       = inr refl

    more-than : (a k : Nat) → suc a ≤ a + suc k
    more-than zero    k = tt
    more-than (suc a) k = more-than a k

    alter : {r r′ : S × Nat} {f f′ : Nat → S × Nat} {K K′ : Nat} → r′ ≡ r → ((d : Nat) → f′ d ≡ f d) → K′ ≡ K → Out r f K → Out r′ f′ K′
    alter refl g refl (whole a b)     = whole (λ d → trans (g d) (a d)) b
    alter refl g refl (short a b c e) = short a b c λ d → subst (λ x → snd x ≤ d) (sym (g (suc d))) (e d)

  rest-within : (k q : Nat) (s : S) → snd (run k q s) ≤ q
  rest-within zero    q       s = subst (λ x → snd x ≤ q) (sym (none q s)) (≤-refl q)
  rest-within (suc k) zero    s = subst (λ x → snd x ≤ 0) (sym (spent k s)) tt
  rest-within (suc k) (suc q) s with known s
  ... | inl e = subst (λ x → snd x ≤ suc q) (sym (over k q s e)) (≤-refl (suc q))
  ... | inr e = subst (λ x → snd x ≤ suc q) (sym (goes k q s e)) (≤-suc (snd (run (left s k) q (tick s))) q (rest-within (left s k) q (tick s)))

  out : (k q : Nat) (s : S) → Out (run k q s) (λ d → run k (q + d) s) (got s + k)
  out zero    q       s = alter (none q s) (λ d → none (q + d) s) (+-zero (got s)) (whole (λ d → refl) (inl refl))
  out (suc k) zero    s with known s
  ... | inl e = alter (spent k s) (λ d → refl) refl (whole by (inr e))
    where
    by : (d : Nat) → run (suc k) d s ≡ (s , d)
    by zero    = spent k s
    by (suc d) = over k d s e
  ... | inr e = alter (spent k s) (λ d → refl) refl (short e (more-than (got s) k) refl λ d → subst (λ x → snd x ≤ d) (sym (goes k d s e)) (rest-within (left s k) d (tick s)))
  out (suc k) (suc q) s with known s
  ... | inl e = alter (over k q s e) (λ d → over k (q + d) s e) refl (whole (λ d → refl) (inr e))
  ... | inr e = alter (goes k q s e) (λ d → goes k (q + d) s e) (sym (counts k s e)) (out (left s k) q (tick s))

------------------------------------------------------------------------
-- The two that there are

module _ {A : Set} where

  on-lists : Machine (Keep.Search A)
  on-lists = record
    { run = λ k q s → stopped (ask-counted k q s) , unspent (ask-counted k q s) ; state-now = standing ; got = got ; tick = Keep.tick by-one ; left = left
    ; none = λ q s → refl ; spent = λ k s → refl ; over = over ; goes = goes ; counts = counts }
    where
    standing : Keep.Search A → Status
    standing (Keep.search′ _ (Keep.state _ ps ws)) = state-of (session ps ws)
    got : Keep.Search A → Nat
    got (Keep.search′ _ (Keep.state vs _ _)) = length vs
    left : Keep.Search A → Nat → Nat
    left (Keep.search′ _ (Keep.state _ [] _))               k = suc k
    left (Keep.search′ _ (Keep.state _ (item _ _ t ∷ _) _)) k = Keep.still t k
    over : (k q : Nat) (s : Keep.Search A) → standing s ≡ exhausted → (stopped (ask-counted (suc k) (suc q) s) , unspent (ask-counted (suc k) (suc q) s)) ≡ (s , suc q)
    over k q (Keep.search′ g (Keep.state vs [] []))      e = refl
    over k q (Keep.search′ g (Keep.state vs [] (_ ∷ _))) ()
    over k q (Keep.search′ g (Keep.state vs (_ ∷ _) _))  ()
    goes : (k q : Nat) (s : Keep.Search A) → standing s ≡ cut → (stopped (ask-counted (suc k) (suc q) s) , unspent (ask-counted (suc k) (suc q) s))
         ≡ (stopped (ask-counted (left s k) q (Keep.tick by-one s)) , unspent (ask-counted (left s k) q (Keep.tick by-one s)))
    goes k q (Keep.search′ g (Keep.state vs [] []))                 ()
    goes k q (Keep.search′ g (Keep.state vs [] (_ ∷ _)))            e = refl
    goes k q (Keep.search′ g (Keep.state vs (item n δ t ∷ p) ws)) e = refl
    counts : (k : Nat) (s : Keep.Search A) → standing s ≡ cut → got (Keep.tick by-one s) + left s k ≡ got s + suc k
    counts k (Keep.search′ g (Keep.state vs [] []))                             ()
    counts k (Keep.search′ g (Keep.state vs [] (_ ∷ _)))                        e = refl
    counts k (Keep.search′ g (Keep.state vs (item n δ (ret v) ∷ p) ws))        e = sym (+-suc (length vs) k)
    counts k (Keep.search′ g (Keep.state vs (item n δ fail ∷ p) ws))           e = refl
    counts k (Keep.search′ g (Keep.state vs (item n δ (choice i l r) ∷ p) ws)) e = by (decided i δ) n
      where
      by : (m : Maybe Bool) (n : Nat) → got (Keep.search′ g (Keep.advanceC m vs ws n δ i l r p)) + suc k ≡ length vs + suc k
      by (just false) n       = refl
      by (just true)  n       = refl
      by nothing      zero    = refl
      by nothing      (suc n) = refl

  compressed-one : Machine (C.Search A)
  compressed-one = record
    { run = λ k q s → stoppedᶜ (ask-countedᶜ k q s) , restᶜ (ask-countedᶜ k q s) ; state-now = standing ; got = got ; tick = C.tick by-one ; left = left
    ; none = λ q s → refl ; spent = λ k s → refl ; over = over ; goes = goes ; counts = counts }
    where
    standing : C.Search A → Status
    standing (C.search′ _ (C.state _ ps ws)) = state-ofᶜ (sessionᶜ ps ws)
    got : C.Search A → Nat
    got (C.search′ _ (C.state vs _ _)) = length vs
    left : C.Search A → Nat → Nat
    left (C.search′ _ (C.state _ [] _))                 k = suc k
    left (C.search′ _ (C.state _ (C.item _ _ t ∷ _) _)) k = Keep.still t k
    over : (k q : Nat) (s : C.Search A) → standing s ≡ exhausted → (stoppedᶜ (ask-countedᶜ (suc k) (suc q) s) , restᶜ (ask-countedᶜ (suc k) (suc q) s)) ≡ (s , suc q)
    over k q (C.search′ g (C.state vs [] []))      e = refl
    over k q (C.search′ g (C.state vs [] (_ ∷ _))) ()
    over k q (C.search′ g (C.state vs (_ ∷ _) _))  ()
    goes : (k q : Nat) (s : C.Search A) → standing s ≡ cut → (stoppedᶜ (ask-countedᶜ (suc k) (suc q) s) , restᶜ (ask-countedᶜ (suc k) (suc q) s))
         ≡ (stoppedᶜ (ask-countedᶜ (left s k) q (C.tick by-one s)) , restᶜ (ask-countedᶜ (left s k) q (C.tick by-one s)))
    goes k q (C.search′ g (C.state vs [] []))                   ()
    goes k q (C.search′ g (C.state vs [] (_ ∷ _)))              e = refl
    goes k q (C.search′ g (C.state vs (C.item n δ t ∷ p) ws)) e = refl
    counts : (k : Nat) (s : C.Search A) → standing s ≡ cut → got (C.tick by-one s) + left s k ≡ got s + suc k
    counts k (C.search′ g (C.state vs [] []))                               ()
    counts k (C.search′ g (C.state vs [] (_ ∷ _)))                          e = refl
    counts k (C.search′ g (C.state vs (C.item n δ (ret v) ∷ p) ws))        e = sym (+-suc (length vs) k)
    counts k (C.search′ g (C.state vs (C.item n δ fail ∷ p) ws))           e = refl
    counts k (C.search′ g (C.state vs (C.item n δ (choice i l r) ∷ p) ws)) e = by (looked-up δ i) n
      where
      by : (m : Maybe Bool) (n : Nat) → got (C.search′ g (C.advanceC m vs ws n δ i l r p)) + suc k ≡ length vs + suc k
      by (just false) n       = refl
      by (just true)  n       = refl
      by nothing      zero    = refl
      by nothing      (suc n) = refl

------------------------------------------------------------------------
-- Requests

data Compared {A : Set} (h : Keeping) (k q : Nat) (x : SessionIn h A) : Set where
  enough  : ((d : Nat) → more-counted-in h (k answers-within (q + d)) x ≡ more-counted-in h (k answers-within q) x)
          → (length (answers-in (more-counted-in h (k answers-within q) x)) ≡ k) ⊎ (state-in h (left-in (more-counted-in h (k answers-within q) x)) ≡ exhausted) → Compared h k q x
  too-few : state-in h (left-in (more-counted-in h (k answers-within q) x)) ≡ cut → suc (length (answers-in (more-counted-in h (k answers-within q) x))) ≤ k
          → transitions-in (more-counted-in h (k answers-within q) x) ≡ q → ((d : Nat) → suc q ≤ transitions-in (more-counted-in h (k answers-within (q + suc d)) x)) → Compared h k q x

private
  -- The rest and the quota grow together.
  same-made : (q r d : Nat) → (q + d) - (r + d) ≡ q - r
  same-made q r zero    = trans (cong (_- (r + 0)) (+-zero q)) (cong (q -_) (+-zero r))
  same-made q r (suc d) = trans (cong (_- (r + suc d)) (+-suc q d)) (trans (cong (suc (q + d) -_) (+-suc r d)) (same-made q r d))

  more-made : (q d r : Nat) → r ≤ d → suc q ≤ (q + suc d) - r
  more-made q d       zero    p = subst (suc q ≤_) (sym (+-suc q d)) (up q d)
    where
    up : (a d : Nat) → a ≤ a + d
    up zero    d = tt
    up (suc a) d = up a d
  more-made q (suc d) (suc r) p = subst (λ n → suc q ≤ n - suc r) (sym (+-suc q (suc d))) (more-made q d r p)

  less-than : (q r : Nat) → q - r ≤ q
  less-than q       zero    = ≤-refl q
  less-than zero    (suc r) = tt
  less-than (suc q) (suc r) = ≤-suc (q - r) q (less-than q r)

  same-length : {A : Set} (vs ws : List A) → length (F.onto vs ws) ≡ length vs + length ws
  same-length []       ws = refl
  same-length (v ∷ vs) ws = trans (same-length vs (v ∷ ws)) (+-suc (length vs) (length ws))

opaque
  unfolding more-counted more-countedᶜ from-list

  within-quota : {A : Set} (h : Keeping) (k q : Nat) (x : SessionIn h A) → transitions-in (more-counted-in h (k answers-within q) x) ≤ q
  within-quota list       k q x = less-than q (unspent (ask-counted k q (resumed x)))
  within-quota compressed k q x = less-than q (restᶜ (ask-countedᶜ k q (resumedᶜ x)))

  compared : {A : Set} (h : Keeping) (k q : Nat) (x : SessionIn h A) → Compared h k q x
  compared {A} list k q x with out on-lists k q (resumed x)
  ... | whole f e = enough (λ d → trans (cong (λ m → from-list (counted-from (q + d) (fst m with-unspent snd m))) (f d)) (cong (reply-in (answers-in (more-counted-in list (k answers-within q) x)) (left-in (more-counted-in list (k answers-within q) x))) (same-made q (unspent (ask-counted k q (resumed x))) d))) (reached e)
    where
    s : Keep.Search A
    s = stopped (ask-counted k q (resumed x))
    reached : (Machine.got on-lists s ≡ k) ⊎ (Machine.state-now on-lists s ≡ exhausted)
            → (length (answers-in (more-counted-in list (k answers-within q) x)) ≡ k) ⊎ (state-in list (left-in (more-counted-in list (k answers-within q) x)) ≡ exhausted)
    reached (inl e) = inl (trans (same-length (Keep.latest (Keep.now′ s)) []) (trans (+-zero _) e))
    reached (inr e) = inr e
  ... | short c l z f = too-few c (subst (λ n → suc n ≤ k) (sym (trans (same-length (Keep.latest (Keep.now′ (stopped (ask-counted k q (resumed x))))) []) (+-zero _))) l) (cong (q -_) z) λ d → more-made q d (unspent (ask-counted k (q + suc d) (resumed x))) (f d)
  compared {A} compressed k q x with out compressed-one k q (resumedᶜ x)
  ... | whole f e = enough (λ d → trans (cong (λ m → counted-fromᶜ (q + d) (fst m with-restᶜ snd m)) (f d)) (cong (reply-in (answers-in (more-counted-in compressed (k answers-within q) x)) (left-in (more-counted-in compressed (k answers-within q) x))) (same-made q (restᶜ (ask-countedᶜ k q (resumedᶜ x))) d))) (reached e)
    where
    s : C.Search A
    s = stoppedᶜ (ask-countedᶜ k q (resumedᶜ x))
    reached : (Machine.got compressed-one s ≡ k) ⊎ (Machine.state-now compressed-one s ≡ exhausted)
            → (length (answers-in (more-counted-in compressed (k answers-within q) x)) ≡ k) ⊎ (state-in compressed (left-in (more-counted-in compressed (k answers-within q) x)) ≡ exhausted)
    reached (inl e) = inl (trans (same-length (C.latest (C.now′ s)) []) (trans (+-zero _) e))
    reached (inr e) = inr e
  ... | short c l z f = too-few c (subst (λ n → suc n ≤ k) (sym (trans (same-length (C.latest (C.now′ (stoppedᶜ (ask-countedᶜ k q (resumedᶜ x))))) []) (+-zero _))) l) (cong (q -_) z) λ d → more-made q d (restᶜ (ask-countedᶜ k (q + suc d) (resumedᶜ x))) (f d)
