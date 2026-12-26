{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19J, three things that a client may keep in order to go on later, each for one
-- tree. It can write all of them down as numbers, and none holds a part of the search.
--
-- A `Mark` has the first limit and the number of answers delivered. It says which answers
-- are still to come, and in which order (`still-to-come`), with their derivations. It
-- doesn't say how far the search has got towards the next one. So the next reply isn't
-- fixed (CA19J.Controls.two-replies).
--
-- A `Checkpoint` has a number more, the transitions spent. That is the very session: one
-- request from the beginning restores it (`restored`), and every later reply is the same.
--
-- A log is the list of the requests. It restores the session too, by definition, and is
-- all that a client can write down with CA11J.Rounds as it is, which reports no transitions.
module CA19J.Marks where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11J.Rounds
open import CA14G.Demand using (ask-is; within)
open import CA17A.Order using (Success; readings)
open import CA18A.Occurrences
open import CA18A.Session using (serve-++)
open import CA19J.Runs

private variable
  A : Set
  v w : A

------------------------------------------------------------------------
-- Lists

drop : Nat → List A → List A
drop zero    xs       = xs
drop (suc n) []       = []
drop (suc n) (x ∷ xs) = drop n xs

private
  drop-readings : {R : A → Set} (xs : List A) (r : (v : A) → v ∈ xs → R v) (ys : List (Σ A R)) → drop (length xs) (readings {D = R} xs r ++ ys) ≡ ys
  drop-readings []       r ys = refl
  drop-readings (x ∷ xs) r ys = drop-readings xs (λ v m → r v (inr m)) ys

  no-longer : {R : A → Set} (xs : List A) (r : (v : A) → v ∈ xs → R v) (ys : List (Σ A R)) → length xs ≤ length (readings {D = R} xs r ++ ys)
  no-longer []       r ys = tt
  no-longer (x ∷ xs) r ys = no-longer xs (λ v m → r v (inr m)) ys

  as-long : {R : A → Set} (xs : List A) (r : (v : A) → v ∈ xs → R v) → length (readings {D = R} xs r) ≡ length xs
  as-long []       r = refl
  as-long (x ∷ xs) r = cong suc (as-long xs (λ v m → r v (inr m)))

  just-once : {a b : A} → just a ≡ just b → a ≡ b
  just-once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

------------------------------------------------------------------------
-- The mark: an ordinal

-- The tree is an index. A mark that stays inside a program can't be used with another tree.
-- Once written down it is two numbers, and whoever reads them back says which tree is meant.
infix 7 from-limit_after_
record Mark {A : Set} (t : Tree A) : Set where
  constructor from-limit_after_
  field
    first     : Nat
    delivered : Nat
open Mark public

-- What is still to come: CA17A's order for the first limit, without as many as were delivered.
suffix : {t : Tree A} → Mark t → List (Success [] t)
suffix {t = t} (from-limit f after n) = drop n (in-order f t)

-- There are that many answers. The end itself is in range, and nothing comes after it.
InRange : {t : Tree A} → Mark t → Set
InRange {t = t} (from-limit f after n) = n ≤ length (in-order f t)

module _ (first : Nat) (t : Tree A) where

  private
    s₀ = by-rounds first t

  -- The mark of a history.
  marked-at : List Request → Mark t
  marked-at rs = from-limit first after length (fst (serve rs s₀))

  -- Whatever comes next is a beginning of the suffix. The history itself isn't in it, only its mark.
  still-to-come : (rs qs : List Request) → Σ (List (Success [] t)) λ more → suffix (marked-at rs) ≡ next-page first t rs qs ++ more
  still-to-come rs qs = let more , e = pages first t rs qs in
    more , trans (cong (drop (length (fst (serve rs s₀)))) e) (drop-readings (fst (serve rs s₀)) (read-given first t rs) (next-page first t rs qs ++ more))

  in-range : (rs : List Request) → InRange (marked-at rs)
  in-range rs = let more , e = occurrences first t rs in
    subst (λ os → length (fst (serve rs s₀)) ≤ length os) (sym e) (no-longer (fst (serve rs s₀)) (read-given first t rs) more)

  -- After two histories with one mark, equal places of the next pages have one origin.
  one-origin : (rs rs′ qs qs′ : List Request) → marked-at rs ≡ marked-at rs′
             → (m : v ∈ fst (serve qs (snd (serve rs s₀)))) (n : w ∈ fst (serve qs′ (snd (serve rs′ s₀))))
             → place _ m ≡ place _ n → _≡_ {A = Success [] t} (v , read-on first t rs qs v m) (w , read-on first t rs′ qs′ w n)
  one-origin rs rs′ qs qs′ e m n p = just-once (trans (sym (named-on first t rs qs m))
    (trans (trans (cong (λ k → in-order first t ‼ (delivered k + place _ m)) e) (cong (λ k → in-order first t ‼ (delivered (marked-at rs′) + k)) p)) (named-on first t rs′ qs′ n)))

------------------------------------------------------------------------
-- The checkpoint: an exact continuation

infix 6 _having-spent_
record Checkpoint {A : Set} (t : Tree A) : Set where
  constructor _having-spent_
  field
    mark        : Mark t
    transitions : Nat
open Checkpoint public

-- One answer more than were delivered is asked for. It isn't found within these transitions,
-- so the search goes on to the last of them.
replay-all : {t : Tree A} → Checkpoint t → List A × Session A
replay-all {t = t} ((from-limit f after n) having-spent T) = more (suc n answers-within T) (by-rounds f t)

module _ (first : Nat) (t : Tree A) (rs : List Request) where

  private
    s₀ = by-rounds first t

  checkpoint : Checkpoint t
  checkpoint = marked-at first t rs having-spent spent rs s₀

  -- What was delivered, and the session that was left.
  restored : replay-all checkpoint ≡ serve rs s₀
  restored = trans (cong (λ r → more (suc (length (fst r)) answers-within spent rs s₀) s₀) (serve-is rs s₀)) (trans (in-one (spent rs s₀) s₀) (sym (serve-is rs s₀)))

  -- So every later reply is the same, with its state.
  goes-on : (qs : List Request) → serve qs (snd (replay-all checkpoint)) ≡ serve qs (snd (serve rs s₀))
  goes-on qs = cong (λ r → serve qs (snd r)) restored

  -- The work that is done again: no more than was done, and that is no more than the quotas.
  repeated : Nat
  repeated = used-by (suc (length (fst (serve rs s₀))) answers-within spent rs s₀) s₀

  repeated-within : (repeated ≤ spent rs s₀) × (spent rs s₀ ≤ quotas rs)
  repeated-within = within (ask-is by-one (suc (length (fst (serve rs s₀)))) (spent rs s₀) (resumed s₀)) , spent-within rs s₀

-- A log needs no theorem of its own. That its replay goes on as the history did is `serve-++`.
log-goes-on : (first : Nat) (t : Tree A) (rs qs : List Request) → snd (serve (rs ++ qs) (by-rounds first t)) ≡ snd (serve qs (snd (serve rs (by-rounds first t))))
log-goes-on first t rs qs = cong snd (serve-++ rs qs (by-rounds first t))

------------------------------------------------------------------------
-- Going back to a mark, within a quota

-- `beyond`: the search is over and gave fewer answers, so no such place exists.
-- `unfinished`: the quota is spent before either is known.
data Found (A : Set) : Set where
  at         : Session A → Found A
  beyond     : Found A
  unfinished : Found A

private
  -- Each result goes to a function, as CA11J.Rounds asks of its clients.
  same? : (a b : Nat) → (a ≡ b) ⊎ (a ≡ b → ⊥)
  same? zero    zero    = inl refl
  same? zero    (suc b) = inr λ ()
  same? (suc a) zero    = inr λ ()
  same? (suc a) (suc b) with same? a b
  ... | inl e = inl (cong suc e)
  ... | inr n = inr λ e → n (cong (λ { zero → a ; (suc c) → c }) e)

  judge : {B C : Set} → B ⊎ C → Status → Session A → Found A
  judge (inl _) _         s = at s
  judge (inr _) exhausted s = beyond
  judge (inr _) cut       s = unfinished

  check : Nat → List A × Session A → Found A
  check n (vs , s) = judge (same? (length vs) n) (state-of s) s

locate : {t : Tree A} → Mark t → (quota : Nat) → Found A
locate {t = t} (from-limit f after n) q = check n (more (n answers-within q) (by-rounds f t))

-- What each result means.
Meant : {t : Tree A} → Mark t → Found A → Set
Meant {t = t} m (at s)     = Σ (List Request) λ rs → (marked-at (first m) t rs ≡ m) × (snd (serve rs (by-rounds (first m) t)) ≡ s)
Meant         m beyond     = InRange m → ⊥
Meant         m unfinished = ⊤

module _ {t : Tree A} (f n q : Nat) where

  private
    s₀ = by-rounds f t
    rs = (n answers-within q) ∷ []

    ++-nothing : (xs : List A) → xs ++ [] ≡ xs
    ++-nothing []       = refl
    ++-nothing (x ∷ xs) = cong (x ∷_) (++-nothing xs)

    count : length (fst (serve rs s₀)) ≡ length (fst (more (n answers-within q) s₀))
    count = cong length (++-nothing (fst (more (n answers-within q) s₀)))

    over : (s : Session A) → state-of s ≡ exhausted → Exhausted (state-of s)
    over s e = subst Exhausted (sym e) tt

    all-of-them : Exhausted (state-of (snd (serve rs s₀))) → length (in-order f t) ≡ length (fst (more (n answers-within q) s₀))
    all-of-them x = trans (cong length (sym (all-occurrences f t rs x))) (trans (as-long (fst (serve rs s₀)) (read-given f t rs)) count)

  located : Meant (from-limit_after_ {t = t} f n) (locate (from-limit_after_ {t = t} f n) q)
  located = go (same? (length (fst (more (n answers-within q) s₀))) n) (state-of (snd (more (n answers-within q) s₀))) refl
    where
    go : (d : (length (fst (more (n answers-within q) s₀)) ≡ n) ⊎ (length (fst (more (n answers-within q) s₀)) ≡ n → ⊥)) (st : Status) → state-of (snd (more (n answers-within q) s₀)) ≡ st
       → Meant (from-limit_after_ {t = t} f n) (judge d st (snd (more (n answers-within q) s₀)))
    go (inl e)  st        x = rs , cong (from-limit f after_) (trans count e) , refl
    go (inr no) exhausted x = λ inside → no (≤-antisym _ n (at-most n q s₀) (subst (n ≤_) (all-of-them (over (snd (more (n answers-within q) s₀)) x)) inside))
    go (inr no) cut       x = tt

-- The contract for a mark. After any history, a quota that isn't smaller than what the
-- history spent finds its mark again, maybe with less of the work after the last answer done.
found-again : (first : Nat) (t : Tree A) (rs : List Request) (q : Nat) → spent rs (by-rounds first t) ≤ q → Σ (Session A) λ s → locate (marked-at first t rs) q ≡ at s
found-again first t rs q p = snd r , go (same? (length (fst r)) n)
  where
  s₀ = by-rounds first t
  n  = length (fst (serve rs s₀))
  r  = more (n answers-within q) s₀
  e : length (fst r) ≡ n
  e = subst (λ x → length (fst (more (length (fst x) answers-within q) s₀)) ≡ length (fst x)) (sym (serve-is rs s₀)) (as-many-again (spent rs s₀) q s₀ p)
  go : (d : (length (fst r) ≡ n) ⊎ (length (fst r) ≡ n → ⊥)) → judge d (state-of (snd r)) (snd r) ≡ at (snd r)
  go (inl _)  = refl
  go (inr no) = ⊥-elim (no e)
