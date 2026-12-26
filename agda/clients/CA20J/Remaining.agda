{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20J, how much of a search is left. Every search of a finite tree is over after a
-- certain number of transitions (`ends`), and that number is unique (`Ends-once`). A
-- request makes only transitions that the search has: what it uses and what is left after
-- it add up to what was left before (`serve-ends`). So the transitions that a history
-- spent can be read off from what is left, and what is left shows in the status of later
-- replies.
module CA20J.Remaining where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Demand using (ticks; asked; ask-is; used; within; after; ending)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA19J.Runs
open Keep using (Search; search′; state; latest; now′; tick; ask; still; advance; advanceC; opened)

private variable
  A : Set

------------------------------------------------------------------------
-- Over, or not

-- What the client reads as `state-of`.
status-of : Search A → Status
status-of s = state-of (snd (paused s))

-- Over after exactly so many transitions.
Ends : Nat → Search A → Set
Ends zero    s = status-of s ≡ exhausted
Ends (suc n) s = (status-of s ≡ cut) × Ends n (tick by-one s)

private
  not-both : {st : Status} → st ≡ exhausted → st ≡ cut → ⊥
  not-both {exhausted} e ()
  not-both {cut}       ()

  over-stays : (s : Search A) → status-of s ≡ exhausted → tick by-one s ≡ s
  over-stays (search′ g (state vs [] []))      e = refl
  over-stays (search′ g (state vs [] (_ ∷ _))) ()
  over-stays (search′ g (state vs (_ ∷ _) ws)) ()

  over-later : (q : Nat) (s : Search A) → status-of s ≡ exhausted → ticks by-one q s ≡ s
  over-later zero    s e = refl
  over-later (suc q) s e = trans (cong (ticks by-one q) (over-stays s e)) (over-later q s e)

-- After q transitions the search is over exactly if q is at least that number.
over-by : (n q : Nat) (s : Search A) → Ends n s → n ≤ q → status-of (ticks by-one q s) ≡ exhausted
over-by zero    q       s e       p = trans (cong status-of (over-later q s e)) e
over-by (suc n) (suc q) s (_ , e) p = over-by n q (tick by-one s) e p

by-then : (n q : Nat) (s : Search A) → Ends n s → status-of (ticks by-one q s) ≡ exhausted → n ≤ q
by-then zero    q       s e       o = tt
by-then (suc n) zero    s (c , _) o = ⊥-elim (not-both o c)
by-then (suc n) (suc q) s (_ , e) o = by-then n q (tick by-one s) e o

Ends-once : (n m : Nat) (s : Search A) → Ends n s → Ends m s → n ≡ m
Ends-once n m s e f = ≤-antisym n m (by-then n m s e (over-by m m s f (≤-refl m))) (by-then m n s f (over-by n n s e (≤-refl n)))

-- What is left after some of these transitions.
Ends-after : (T n : Nat) (s : Search A) → Ends (T + n) s → Ends n (ticks by-one T s)
Ends-after zero    n s e       = e
Ends-after (suc T) n s (_ , e) = Ends-after T n (tick by-one s) e

------------------------------------------------------------------------
-- There is such a number. A bound on what is left goes down with each transition.

private
  size : Tree A → Nat
  size (ret _)        = 1
  size (choice _ l r) = 3 + (size l + size r)
  size fail           = 1

  pendings : List (Item A) → Nat
  pendings []               = 0
  pendings (item n δ t ∷ k) = size t + pendings k

  waitings : List (Waiting A) → Nat
  waitings []                   = 0
  waitings (waits δ i l r ∷ ws) = suc ((size l + size r) + waitings ws)

  bound : Search A → Nat
  bound (search′ g (state vs k ws)) = pendings k + waitings ws

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  up : (a : Nat) → a ≤ suc a
  up a = ≤-suc a a (≤-refl a)

  same-up : {a b : Nat} → a ≡ b → a ≤ suc b
  same-up {a} refl = up a

  same-up₂ : {a b : Nat} → a ≡ b → a ≤ suc (suc b)
  same-up₂ {a} refl = ≤-suc a (suc a) (up a)

  left-of : (a b : Nat) → a ≤ a + b
  left-of a b = subst (_≤ a + b) (+-zero a) (≤-both a a 0 b (≤-refl a) tt)

  opened-size : (g : Nat) (ws : List (Waiting A)) (k : List (Item A)) → pendings (opened g ws k) ≤ waitings ws + pendings k
  opened-size g []                   k = ≤-refl (pendings k)
  opened-size g (waits δ i l r ∷ ws) k = ≤-trans (pendings (opened g ws k′)) (waitings ws + pendings k′) (suc (((size l + size r) + waitings ws) + pendings k))
    (opened-size g ws k′) (same-up same)
    where
    k′ = item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ k
    same : waitings ws + pendings k′ ≡ ((size l + size r) + waitings ws) + pendings k
    same = trans (cong (waitings ws +_) (sym (+-assoc (size l) (size r) (pendings k)))) (trans (sym (+-assoc (waitings ws) (size l + size r) (pendings k)))
      (cong (_+ pendings k) (+-comm (waitings ws) (size l + size r))))

  side : (a b k w : Nat) → a ≤ b → suc ((a + k) + w) ≤ ((3 + b) + k) + w
  side a b k w p = ≤-trans ((a + k) + w) ((b + k) + w) (2 + ((b + k) + w)) (≤-both (a + k) (b + k) w w (≤-both a b k k p (≤-refl k)) (≤-refl w))
    (same-up₂ {(b + k) + w} refl)

  choice-size : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (g n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
              → suc (bound (search′ g (advanceC d vs ws n δ i l r k))) ≤ ((3 + (size l + size r)) + pendings k) + waitings ws
  choice-size (just false) vs ws g n       δ i l r k = side (size l) (size l + size r) (pendings k) (waitings ws) (left-of (size l) (size r))
  choice-size (just true)  vs ws g n       δ i l r k = side (size r) (size l + size r) (pendings k) (waitings ws) (subst (size r ≤_) (+-comm (size r) (size l)) (left-of (size r) (size l)))
  choice-size nothing      vs ws g zero    δ i l r k = same-up same
    where
    same : pendings k + suc ((size l + size r) + waitings ws) ≡ suc (((size l + size r) + pendings k) + waitings ws)
    same = trans (+-suc (pendings k) _) (cong suc (trans (sym (+-assoc (pendings k) (size l + size r) (waitings ws))) (cong (_+ waitings ws) (+-comm (pendings k) (size l + size r)))))
  choice-size nothing      vs ws g (suc n) δ i l r k = same-up₂ (cong (_+ waitings ws) (sym (+-assoc (size l) (size r) (pendings k))))

  goes-down : (s : Search A) → status-of s ≡ cut → suc (bound (tick by-one s)) ≤ bound s
  goes-down (search′ g (state vs [] [])) ()
  goes-down (search′ g (state vs [] (waits δ i l r ∷ ws))) c =
    subst (pendings (opened g ws k′) + 0 ≤_) (trans (cong (λ m → waitings ws + (size l + m)) (+-zero (size r))) (+-comm (waitings ws) (size l + size r)))
      (subst (_≤ waitings ws + pendings k′) (sym (+-zero (pendings (opened g ws k′)))) (opened-size g ws k′))
    where k′ = item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ []
  goes-down (search′ g (state vs (item n δ (ret v) ∷ k) ws))        c = ≤-refl (pendings k + waitings ws)
  goes-down (search′ g (state vs (item n δ (choice i l r) ∷ k) ws)) c = choice-size (decided i δ) vs ws g n δ i l r k
  goes-down (search′ g (state vs (item n δ fail ∷ k) ws))           c = ≤-refl (pendings k + waitings ws)

  ends-within : (b : Nat) (s : Search A) → bound s ≤ b → Σ Nat λ n → Ends n s
  ends-within b s p = by (status-of s) refl b p
    where
    by : (st : Status) → status-of s ≡ st → (b : Nat) → bound s ≤ b → Σ Nat λ n → Ends n s
    by exhausted e b       p = zero , e
    by cut       c zero    p = ⊥-elim (≤-trans (suc (bound (tick by-one s))) (bound s) zero (goes-down s c) p)
    by cut       c (suc b) p = let n , e = ends-within b (tick by-one s) (≤-trans (suc (bound (tick by-one s))) (bound s) (suc b) (goes-down s c) p) in suc n , (c , e)

ends : (s : Search A) → Σ Nat λ n → Ends n s
ends s = ends-within (bound s) s (≤-refl (bound s))

------------------------------------------------------------------------
-- What a request uses, and what it leaves

private
  ask-ends : (k q n : Nat) (s : Search A) → Ends n (ask by-one k q s) → Ends (used (ask-is by-one k q s) + n) s
  ask-ends zero    q       n s                                       e = e
  ask-ends (suc k) zero    n s                                       e = e
  ask-ends (suc k) (suc q) n (search′ g (state vs [] []))            e = e
  ask-ends (suc k) (suc q) n (search′ g (state vs [] ws@(_ ∷ _)))    e
    with ask-is by-one (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])) | ask-ends (suc k) q n (search′ (by-one g) (state vs (opened g ws []) [])) e
  ... | asked u w a (inl f) | h = refl , h
  ... | asked u w a (inr f) | h = refl , h
  ask-ends (suc k) (suc q) n (search′ g (state vs (item m δ t ∷ p) ws)) e
    with ask-is by-one (still t k) q (search′ g (advance vs ws m δ t p)) | ask-ends (still t k) q n (search′ g (advance vs ws m δ t p)) e
  ... | asked u w a (inl f) | h = refl , h
  ... | asked u w a (inr f) | h = refl , h

  -- Neither the answers that are held nor handing them over changes what is left.
  hold-status : (us : List A) (s : Search A) → status-of (hold us s) ≡ status-of s
  hold-status us (search′ g (state vs ps ws)) = refl

  hold-ends : (n : Nat) (us : List A) (s : Search A) → Ends n s → Ends n (hold us s)
  hold-ends zero    us s e       = trans (hold-status us s) e
  hold-ends (suc n) us s (c , e) = trans (hold-status us s) c , subst (Ends n) (sym (tick-hold us s)) (hold-ends n us (tick by-one s) e)

  tick-gap : (s : Search A) → Keep.gap (tick by-one s) ≡ Keep.gap s
  tick-gap (search′ g (state vs [] []))               = refl
  tick-gap (search′ g (state vs [] (_ ∷ _)))          = refl
  tick-gap (search′ g (state vs (item n δ t ∷ k) ws)) = refl

  ticks-gap : (T : Nat) (s : Search A) → Keep.gap (ticks by-one T s) ≡ Keep.gap s
  ticks-gap zero    s = refl
  ticks-gap (suc T) s = trans (ticks-gap T (tick by-one s)) (tick-gap s)

  from-session : (n : Nat) (s : Search A) → Keep.gap s ≡ zero → Ends n (resumed (snd (paused s))) → Ends n s
  from-session n (search′ .zero (state vs ps ws)) refl e = hold-ends n vs (resumed (session ps ws)) e

-- A session with so many transitions left.
Left : Nat → Session A → Set
Left n x = Ends n (resumed x)

one-left : (r : Request) (n : Nat) (x : Session A) → Left n (snd (more r x)) → Left (used-by r x + n) x
one-left (k answers-within q) n x e = ask-ends k q n (resumed x) (from-session n a one-gap (subst (λ m → Left n (snd m)) (more-is k q x) e))
  where
  a = ask by-one k q (resumed x)
  one-gap : Keep.gap a ≡ zero
  one-gap = trans (cong Keep.gap (after (ask-is by-one k q (resumed x)))) (ticks-gap (used (ask-is by-one k q (resumed x))) (resumed x))

serve-ends : (rs : List Request) (n : Nat) (x : Session A) → Left n (snd (serve rs x)) → Left (spent rs x + n) x
serve-ends []       n x e = e
serve-ends (r ∷ rs) n x e = subst (λ m → Left m x) (sym (+-assoc (used-by r x) (spent rs (snd (more r x))) n)) (one-left r (spent rs (snd (more r x)) + n) x (serve-ends rs n (snd (more r x)) e))
