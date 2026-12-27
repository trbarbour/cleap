{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29I, the bounds. After each command of any history, under any policy, all sessions
-- together hold at most `budget` places (`within-budget`), and there are at most `slots` of
-- them (`within-slots`). Both are counted by CA28Q's `places`, which counts a place once for
-- each session that has it. A name is larger than all names of the sessions that were there
-- when it was given (`Kept.older`).
--
-- The rest says what the budget is used for: while there is room, nothing is given up and the
-- longer index is kept (`lookup-keeps`), a fork shares its places (`fork-shares`), and a
-- session that is released gives back just its own charge (`release-returns`).
module CA29I.Within where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; test-true ; +-assoc ; +-comm ; +-mono ; more ; +-suc ; restores ; ≤-cancel)
open import CA14C.Project using () renaming (size to length)
open import CA27G.Index using (session ; ask)
open import CA28Q.Bounded
open import CA28Q.Bound using (request-within ; seat-empty ; dropped-fewer)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA29I.Pool

private variable
  A : Set
  m : Nat

-- All places of all sessions, each session counted by itself. That is CA28Q's `logical`.
held-in : List (Live A) → Nat
held-in []       = 0
held-in (S ∷ Ss) = places (Bounded.index (Live.held S)) + held-in Ss

-- The charge of a session is the number of its places.
Honest : Live A → Set
Honest (live _ _ S) = Bounded.used S ≡ places (Bounded.index S)

held-is : (Ss : List (Live A)) → All Honest Ss → held-in Ss ≡ charge Ss
held-is []       h        = refl
held-is (S ∷ Ss) (h , hs) = trans (cong (_+ held-in Ss) (sym h)) (cong (charge-of S +_) (held-is Ss hs))

record Kept (P : Pool A) : Set where
  constructor kept
  open Pool P
  field
    honest : All Honest sessions
    enough : charge sessions ≤ budget
    few    : length sessions ≤ slots
    older  : All (λ S → suc (Live.name S) ≤ next) sessions

empty-kept : (s b : Nat) → Kept {A} (empty s b)
empty-kept s b = kept tt tt tt tt

------------------------------------------------------------------------
-- 1. What `taken` leaves

private
  Splits : List (Live A) → Maybe (Live A × List (Live A)) → Set
  Splits all nothing         = ⊤
  Splits all (just (S , Ss)) = (charge all ≡ charge-of S + charge Ss) × (length all ≡ suc (length Ss))

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

taken-splits : (n : Nat) (all : List (Live A)) → Splits all (taken Live.name n all)
taken-splits n []       = tt
taken-splits n (S ∷ Ss) = by (n == Live.name S)
  where
  put : (r : Maybe (Live _ × List (Live _))) → Splits Ss r → Splits (S ∷ Ss) (beside S r)
  put nothing         _       = tt
  put (just (T , Ts)) (e , l) = trans (cong (charge-of S +_) e) (swap (charge-of S) (charge-of T) (charge Ts)) , cong suc l
  by : (b : Bool) → Splits (S ∷ Ss) (taken-if b Live.name n S Ss)
  by true  = refl , refl
  by false = put (taken Live.name n Ss) (taken-splits n Ss)

------------------------------------------------------------------------
-- 2. Places that are given up

dropped-all : (S : Bounded A m) → Bounded.used (evict [] S) ≡ 0
dropped-all {m = m} (bounded l cs s u (session ws δ fs t)) = seat-empty m fs _

given-up-kept : (ns : List Nat) (S : Live A) → Honest S → Honest (given-up ns S) × ((charge-of (given-up ns S) ≤ charge-of S) × (Live.name (given-up ns S) ≡ Live.name S))
given-up-kept ns S@(live n q T) h = by (among n ns)
  where
  by : (b : Bool) → Honest (given-up-if b S) × ((charge-of (given-up-if b S) ≤ charge-of S) × (Live.name (given-up-if b S) ≡ Live.name S))
  by true  = refl , subst (_≤ Bounded.used T) (sym (dropped-all T)) tt , refl
  by false = h , ≤-refl (Bounded.used T) , refl

Older : Nat → Live A → Set
Older x S = suc (Live.name S) ≤ x

all-given-up-kept : (ns : List Nat) (x : Nat) (Ss : List (Live A)) → All Honest Ss → All (Older x) Ss
                  → All Honest (all-given-up ns Ss) × ((charge (all-given-up ns Ss) ≤ charge Ss) × ((length (all-given-up ns Ss) ≡ length Ss) × All (Older x) (all-given-up ns Ss)))
all-given-up-kept ns x []       h        o        = tt , tt , refl , tt
all-given-up-kept ns x (S ∷ Ss) (h , hs) (o , os) =
  (fst one , fst all) , +-mono (charge-of (given-up ns S)) (charge-of S) (charge (all-given-up ns Ss)) (charge Ss) (fst (snd one)) (fst (snd all)) , cong suc (fst (snd (snd all))) , (subst (λ n → suc n ≤ x) (sym (snd (snd one))) o , snd (snd (snd all)))
  where
  one = given-up-kept ns S h
  all = all-given-up-kept ns x Ss hs os

-- Room is made: the charges don't grow, and the sessions and their names stay.
record Smaller (x : Nat) (S : Live A) (Ss : List (Live A)) (r : Live A × List (Live A)) : Set where
  constructor smaller
  field
    first-honest : Honest (fst r)
    rest-honest  : All Honest (snd r)
    less         : (charge-of (fst r) + charge (snd r)) ≤ (charge-of S + charge Ss)
    as-many      : length (snd r) ≡ length Ss
    first-older  : Older x (fst r)
    rest-older   : All (Older x) (snd r)

roomy-smaller : (p : Policy) (b n x : Nat) (S : Live A) (Ss : List (Live A)) → Honest S → All Honest Ss → Older x S → All (Older x) Ss → Smaller x S Ss (roomy p b n S Ss)
roomy-smaller p b n x S Ss h hs o os = by ((n + (charge-of S + charge Ss)) ≤ᵇ b)
  where
  ns  = p b n (charges (S ∷ Ss))
  one = given-up-kept ns S h
  all = all-given-up-kept ns x Ss hs os
  by : (c : Bool) → Smaller x S Ss (roomy-if c p b n S Ss)
  by true  = smaller h hs (≤-refl (charge-of S + charge Ss)) refl o os
  by false = smaller (fst one) (fst all) (+-mono (charge-of (given-up ns S)) (charge-of S) (charge (all-given-up ns Ss)) (charge Ss) (fst (snd one)) (fst (snd all))) (fst (snd (snd all))) (subst (λ n → suc n ≤ x) (sym (snd (snd one))) o) (snd (snd (snd all)))

------------------------------------------------------------------------
-- 3. One command

private
  -- What the others leave of the budget
  own-share : (u c b : Nat) → (u + c) ≤ b → (u ≤ (b - c)) × ((b - c) + c ≡ b)
  own-share u c b h = ≤-cancel c u (b - c) (subst (c + u ≤_) (sym whole) (subst (_≤ b) (+-comm u c) h)) , trans (+-comm (b - c) c) whole
    where
    whole : c + (b - c) ≡ b
    whole = restores b c (≤-trans c (u + c) b (more u c) h)

  up : (a b : Nat) → a ≤ b → a ≤ suc b
  up a b = ≤-suc a b

  all-up : (x : Nat) (Ss : List (Live A)) → All (Older x) Ss → All (Older (suc x)) Ss
  all-up x []       o        = tt
  all-up x (S ∷ Ss) (o , os) = up (suc (Live.name S)) x o , all-up x Ss os

module _ {A : Set} (p : Policy) where

  looked-up-kept : (s b x k : Nat) (r : Live A × List (Live A)) → Honest (fst r) → All Honest (snd r) → (charge-of (fst r) + charge (snd r)) ≤ b
                 → suc (length (snd r)) ≤ s → Older x (fst r) → All (Older x) (snd r) → Kept (snd (looked-up p s b x k r))
  looked-up-kept s b x k (live n q S@(bounded _ _ _ u _) , Ss) h hs e l o os =
    kept (fst (snd now) , hs) (subst (Bounded.used (snd (request (limited (b - charge Ss) S) k)) + charge Ss ≤_) (snd share) (+-mono (Bounded.used (snd (request (limited (b - charge Ss) S) k))) (b - charge Ss) (charge Ss) (charge Ss) (snd (snd now)) (≤-refl (charge Ss)))) l (o , os)
    where
    share = own-share u (charge Ss) b e
    now   = request-within (b - charge Ss) (limited (b - charge Ss) S) (refl , h , fst share) k

  copied-kept : (s b x : Nat) (r : Live A × List (Live A)) → Honest (fst r) → All Honest (snd r) → (charge-of (fst r) + charge (snd r)) ≤ b
              → suc (suc (length (snd r))) ≤ s → Older x (fst r) → All (Older x) (snd r) → Kept (snd (copied-if-room p s b x r))
  copied-kept s b x (S@(live n q T) , Ss) h hs e l o os = by ((charge-of S + (charge-of S + charge Ss)) ≤ᵇ b) (tested (charge-of S + (charge-of S + charge Ss)) b)
    where
    ages = ≤-refl (suc x) , up (suc n) x o , all-up x Ss os
    by : (c : Bool) → Means (charge-of S + (charge-of S + charge Ss)) b c → Kept (snd (copied p s b x c (S , Ss)))
    by true  g    = kept (h , h , hs) g l ages
    by false _    = kept (refl , h , hs) (subst (λ u → u + (charge-of S + charge Ss) ≤ b) (sym (dropped-all T)) e) l ages

  told-kept : (c : Command A) (P : Pool A) → Kept P → Kept (snd (told p c P))
  told-kept (open-new q@(question m ws f δ t)) (pool s b x all) K@(kept h e l o) = by (length all < s) (tested (suc (length all)) s)
    where
    by : (c : Bool) → Means (suc (length all)) s c → Kept (snd (on-open p s b x c all q))
    by true  free = kept (sym (seat-empty m _ _) , h) e free (≤-refl (suc x) , all-up x all o)
    by false _    = K
  told-kept (fork n) (pool s b x all) K@(kept h e l o) = by (length all < s) (tested (suc (length all)) s) (taken Live.name n all) (taken-splits n all) (taken-all Honest Live.name n all h) (taken-all (Older x) Live.name n all o)
    where
    by : (c : Bool) → Means (suc (length all)) s c → (r : Maybe (Live A × List (Live A))) → Splits all r → All-found Honest r → All-found (Older x) r → Kept (snd (on-fork p s b x c all r))
    by true  _    nothing         _         _        _        = K
    by false _    nothing         _         _        _        = K
    by false _    (just _)        _         _        _        = K
    by true  free (just (S , Ss)) (c , l′) (g , gs) (y , ys) =
      copied-kept s b x r first-honest rest-honest (≤-trans (charge-of (fst r) + charge (snd r)) (charge-of S + charge Ss) b less (subst (_≤ b) c e))
        (subst (λ k → suc (suc k) ≤ s) (sym as-many) (subst (λ k → suc k ≤ s) l′ free)) first-older rest-older
      where
      r = roomy p b (charge-of S) S Ss
      open Smaller (roomy-smaller p b (charge-of S) x S Ss g gs y ys)
  told-kept (lookup n k) (pool s b x all) K@(kept h e l o) = by (taken Live.name n all) (taken-splits n all) (taken-all Honest Live.name n all h) (taken-all (Older x) Live.name n all o)
    where
    by : (r : Maybe (Live A × List (Live A))) → Splits all r → All-found Honest r → All-found (Older x) r → Kept (snd (on-lookup p s b x k all r))
    by nothing         _        _        _        = K
    by (just (S , Ss)) (c , l′) (g , gs) (y , ys) =
      looked-up-kept s b x k r first-honest rest-honest (≤-trans (charge-of (fst r) + charge (snd r)) (charge-of S + charge Ss) b less (subst (_≤ b) c e))
        (subst (λ k → suc k ≤ s) (sym as-many) (subst (_≤ s) l′ l)) first-older rest-older
      where
      W = wants (Live.held S) k
      r = roomy p b W S Ss
      open Smaller (roomy-smaller p b W x S Ss g gs y ys)
  told-kept (release n) (pool s b x all) K@(kept h e l o) = by (taken Live.name n all) (taken-splits n all) (taken-all Honest Live.name n all h) (taken-all (Older x) Live.name n all o)
    where
    by : (r : Maybe (Live A × List (Live A))) → Splits all r → All-found Honest r → All-found (Older x) r → Kept (snd (on-release p s b x all r))
    by nothing         _        _        _        = K
    by (just (S , Ss)) (c , l′) (g , gs) (y , ys) = kept gs (≤-trans (charge Ss) (charge-of S + charge Ss) b (more (charge-of S) (charge Ss)) (subst (_≤ b) c e))
      (≤-trans (length Ss) (suc (length Ss)) s (more 1 (length Ss)) (subst (_≤ s) l′ l)) ys
  told-kept (clear n bs) (pool s b x all) K@(kept h e l o) = by (taken Live.name n all) (taken-splits n all) (taken-all Honest Live.name n all h) (taken-all (Older x) Live.name n all o)
    where
    by : (r : Maybe (Live A × List (Live A))) → Splits all r → All-found Honest r → All-found (Older x) r → Kept (snd (on-clear p s b x bs all r))
    by nothing                 _        _        _        = K
    by (just (S@(live n′ q T) , Ss)) (c , l′) (g , gs) (y , ys) =
      kept (refl , gs) (≤-trans (Bounded.used (evict bs T) + charge Ss) (charge-of S + charge Ss) b (+-mono (Bounded.used (evict bs T)) (charge-of S) (charge Ss) (charge Ss) (fewer T g) (≤-refl (charge Ss))) (subst (_≤ b) c e)) (subst (_≤ s) l′ l) (y , ys)
      where
      fewer : {m : Nat} (T : Bounded A m) → Bounded.used T ≡ places (Bounded.index T) → Bounded.used (evict bs T) ≤ Bounded.used T
      fewer {m} (bounded _ cs _ u (session ws δ fs t)) g = subst (places-in m fs (dropped m fs ws bs cs t) ≤_) (sym g) (dropped-fewer m fs ws bs cs t)

  -- Neither number is ever changed.
  same-limits : (c : Command A) (P : Pool A) → (Pool.slots (snd (told p c P)) ≡ Pool.slots P) × (Pool.budget (snd (told p c P)) ≡ Pool.budget P)
  same-limits (open-new q@(question _ _ _ _ _)) (pool s b x all) with length all < s
  ... | true  = refl , refl
  ... | false = refl , refl
  same-limits (fork n) (pool s b x all) with length all < s | taken Live.name n all
  ... | true  | nothing         = refl , refl
  ... | false | nothing         = refl , refl
  ... | false | just _          = refl , refl
  ... | true  | just (S , Ss) = by (roomy p b (charge-of S) S Ss)
    where
    by : (r : Live A × List (Live A)) → (Pool.slots (snd (copied-if-room p s b x r)) ≡ s) × (Pool.budget (snd (copied-if-room p s b x r)) ≡ b)
    by (T , Ts) with (charge-of T + (charge-of T + charge Ts)) ≤ᵇ b
    ... | true  = refl , refl
    ... | false = refl , refl
  same-limits (lookup n k) (pool s b x all) with taken Live.name n all
  ... | nothing = refl , refl
  ... | just _  = refl , refl
  same-limits (release n) (pool s b x all) with taken Live.name n all
  ... | nothing = refl , refl
  ... | just _  = refl , refl
  same-limits (clear n bs) (pool s b x all) with taken Live.name n all
  ... | nothing = refl , refl
  ... | just _  = refl , refl

  ----------------------------------------------------------------------
  -- 4. Any history

  Bounds : Nat → Nat → Told A → Set
  Bounds s b (_ , P) = (held-in (Pool.sessions P) ≤ b) × (length (Pool.sessions P) ≤ s)

  history-kept : (cs : List (Command A)) (P : Pool A) → Kept P → All (λ r → Kept (snd r) × Bounds (Pool.slots P) (Pool.budget P) r) (history p cs P)
  history-kept []       P K = tt
  history-kept (c ∷ cs) P K = (now , subst (held-in (Pool.sessions P′) ≤_) (snd same) (subst (_≤ Pool.budget P′) (sym (held-is (Pool.sessions P′) (Kept.honest now))) (Kept.enough now)) , subst (length (Pool.sessions P′) ≤_) (fst same) (Kept.few now)) ,
    subst (λ s → All (λ r → Kept (snd r) × Bounds s (Pool.budget P) r) (history p cs P′)) (fst same) (subst (λ b → All (λ r → Kept (snd r) × Bounds (Pool.slots P′) b r) (history p cs P′)) (snd same) (history-kept cs P′ now))
    where
    P′   = snd (told p c P)
    now  = told-kept c P K
    same = same-limits c P

  private
    each : {E : Set} {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
    each f []       h        = tt
    each f (x ∷ xs) (h , hs) = f h , each f xs hs

  within-budget : (s b : Nat) (cs : List (Command A)) → All (λ r → held-in (Pool.sessions (snd r)) ≤ b) (history p cs (empty s b))
  within-budget s b cs = each (λ h → fst (snd h)) (history p cs (empty s b)) (history-kept cs (empty s b) (empty-kept s b))

  within-slots : (s b : Nat) (cs : List (Command A)) → All (λ r → length (Pool.sessions (snd r)) ≤ s) (history p cs (empty s b))
  within-slots s b cs = each (λ h → snd (snd h)) (history p cs (empty s b)) (history-kept cs (empty s b) (empty-kept s b))

  ----------------------------------------------------------------------
  -- 5. While there is room. The session that is asked is the first one here; `taken` puts it there.

  no-one-gives-up : (b n : Nat) (S : Live A) (Ss : List (Live A)) → (n + (charge-of S + charge Ss)) ≤ b → roomy p b n S Ss ≡ (S , Ss)
  no-one-gives-up b n S Ss h = cong (λ c → roomy-if c p b n S Ss) (test-true (n + (charge-of S + charge Ss)) b h)

  -- A number adds just what it wants, and the others keep all they have.
  lookup-keeps : (s b x k : Nat) (S : Live A) (Ss : List (Live A)) → (wants (Live.held S) k + (charge-of S + charge Ss)) ≤ b
               → charge (Pool.sessions (snd (looked-up p s b x k (roomy p b (wants (Live.held S) k) S Ss)))) ≡ wants (Live.held S) k + (charge-of S + charge Ss)
  lookup-keeps s b x k S@(live n q T@(bounded _ cs z u i)) Ss h =
    trans (cong (λ r → charge (Pool.sessions (snd (looked-up p s b x k r)))) (no-one-gives-up b (wants T k) S Ss h)) (by (k < z) refl)
    where
    L = b - charge Ss
    C = charge Ss
    room-is : (w : Nat) → (w + (u + C)) ≤ b → (u + w) ≤ L
    room-is w g = fst (own-share (u + w) C b (subst (_≤ b) (trans (sym (+-assoc w u C)) (cong (_+ C) (+-comm w u))) g))
    grown : (w : Nat) → (w + (u + C)) ≤ b → Bounded.used (snd (settled (room w u L) w (limited L T) (ask i k))) ≡ w + u
    grown zero    g = refl
    grown (suc w) g = trans (cong (λ c → Bounded.used (snd (settled (if-room c) (suc w) (limited L T) (ask i k)))) (test-true (suc (u + w)) L (subst (_≤ L) (+-suc u w) (room-is (suc w) g)))) (+-comm u (suc w))
    by : (c : Bool) → (k < z) ≡ c → Bounded.used (snd (request (limited L T) k)) + C ≡ wants T k + (u + C)
    by false e = trans (cong (λ c → Bounded.used (snd (in-range c (limited L T) k)) + C) e) (cong (λ c → wants-if c T k + (u + C)) (sym e))
    by true  e = trans (cong (λ c → Bounded.used (snd (in-range c (limited L T) k)) + C) e)
      (trans (cong (_+ C) (grown (adding i k) (subst (λ c → (wants-if c T k + (u + C)) ≤ b) e h))) (trans (+-assoc (adding i k) u C) (cong (λ c → wants-if c T k + (u + C)) (sym e))))

  -- A fork shares its places, and they are charged a second time.
  fork-shares : (s b x : Nat) (S : Live A) (Ss : List (Live A)) → (charge-of S + (charge-of S + charge Ss)) ≤ b
              → copied-if-room p s b x (roomy p b (charge-of S) S Ss) ≡ (forked x shared , pool s b (suc x) (live x (Live.about S) (Live.held S) ∷ S ∷ Ss))
  fork-shares s b x S@(live n q T) Ss h = trans (cong (copied-if-room p s b x) (no-one-gives-up b (charge-of S) S Ss h)) (cong (λ c → copied p s b x c (S , Ss)) (test-true (charge-of S + (charge-of S + charge Ss)) b h))

  -- After a release there is so much more room, and one slot.
  release-returns : (n : Nat) (P : Pool A) (S : Live A) (Ss : List (Live A)) → taken Live.name n (Pool.sessions P) ≡ just (S , Ss)
                  → (told p (release n) P ≡ (released , pool (Pool.slots P) (Pool.budget P) (Pool.next P) Ss))
                  × ((charge (Pool.sessions P) ≡ charge-of S + charge Ss) × (length (Pool.sessions P) ≡ suc (length Ss)))
  release-returns n (pool s b x all) S Ss e = cong (on-release p s b x all) e , subst (Splits all) e (taken-splits n all)
