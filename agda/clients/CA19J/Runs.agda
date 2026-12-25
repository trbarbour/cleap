{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19J, what any requests come to in transitions. A client asks for some answers
-- within some quota, and then for others. Whatever it asks, it gets what the search has
-- after some number of transitions, and is left with the session of that moment
-- (`serve-is`). `spent` is that number. So two histories differ in nothing but it.
--
-- One request can then do the work of all (`in-one`): it asks for one answer more than they
-- gave, within what they spent. It can't find that answer, so it goes on to the last
-- transition, also through those that failed after the last answer.
module CA19J.Runs where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto; length)
open import CA11F.Meaning using (onto-[])
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Demand using (ticks; Asked; ask-is; used; within; after; ending)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open Keep using (Search; search′; State; state; latest; now′; gap; tick; ask; still; advance; advanceC; opened)

private variable
  A : Set

------------------------------------------------------------------------
-- Numbers

+-zero : (a : Nat) → a + 0 ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

+-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

≤-both : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
≤-both zero    zero    c d p q = q
≤-both zero    (suc b) c d p q = ≤-trans c (b + d) (suc (b + d)) (≤-both zero b c d tt q) (≤-suc (b + d) (b + d) (≤-refl (b + d)))
≤-both (suc a) (suc b) c d p q = ≤-both a b c d p q

≤-antisym : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
≤-antisym zero    zero    p q = refl
≤-antisym (suc a) (suc b) p q = cong suc (≤-antisym a b p q)

≤-is : {a b : Nat} → a ≡ b → a ≤ b
≤-is {a} refl = ≤-refl a

one-too-many : (a : Nat) → suc a ≤ a → ⊥
one-too-many (suc a) p = one-too-many a p

remaining : (a b : Nat) → a ≤ b → Σ Nat λ d → b ≡ a + d
remaining zero    b       p = b , refl
remaining (suc a) (suc b) p = let d , e = remaining a b p in d , cong suc e

------------------------------------------------------------------------
-- Answers that are held don't change what the search does

hold : List A → Search A → Search A
hold us (search′ g (state vs k ws)) = search′ g (state (vs ++ us) k ws)

private
  advanceC-hold : (us : List A) (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (g n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                → search′ g (advanceC d (vs ++ us) ws n δ i l r k) ≡ hold us (search′ g (advanceC d vs ws n δ i l r k))
  advanceC-hold us (just false) vs ws g n       δ i l r k = refl
  advanceC-hold us (just true)  vs ws g n       δ i l r k = refl
  advanceC-hold us nothing      vs ws g zero    δ i l r k = refl
  advanceC-hold us nothing      vs ws g (suc n) δ i l r k = refl

tick-hold : (us : List A) (s : Search A) → tick by-one (hold us s) ≡ hold us (tick by-one s)
tick-hold us (search′ g (state vs [] []))                         = refl
tick-hold us (search′ g (state vs [] (w ∷ ws)))                   = refl
tick-hold us (search′ g (state vs (item n δ (ret v) ∷ k) ws))     = refl
tick-hold us (search′ g (state vs (item n δ (choice i l r) ∷ k) ws)) = advanceC-hold us (decided i δ) vs ws g n δ i l r k
tick-hold us (search′ g (state vs (item n δ fail ∷ k) ws))        = refl

ticks-hold : (T : Nat) (us : List A) (s : Search A) → ticks by-one T (hold us s) ≡ hold us (ticks by-one T s)
ticks-hold zero    us s = refl
ticks-hold (suc T) us s = trans (cong (ticks by-one T) (tick-hold us s)) (ticks-hold T us (tick by-one s))

ticks-+ : (T U : Nat) (s : Search A) → ticks by-one (T + U) s ≡ ticks by-one U (ticks by-one T s)
ticks-+ zero    U s = refl
ticks-+ (suc T) U s = ticks-+ T U (tick by-one s)

private
  tick-gap : (s : Search A) → gap (tick by-one s) ≡ gap s
  tick-gap (search′ g (state vs [] []))               = refl
  tick-gap (search′ g (state vs [] (w ∷ ws)))         = refl
  tick-gap (search′ g (state vs (item n δ t ∷ k) ws)) = refl

  ticks-gap : (T : Nat) (s : Search A) → gap (ticks by-one T s) ≡ gap s
  ticks-gap zero    s = refl
  ticks-gap (suc T) s = trans (ticks-gap T (tick by-one s)) (tick-gap s)

  -- A search whose step is one is the session that it leaves, with its answers held.
  held : (s : Search A) → gap s ≡ zero → s ≡ hold (latest (now′ s)) (resumed (snd (paused s)))
  held (search′ .zero (state vs ps ws)) refl = refl

  onto-++ : (vs us ys : List A) → onto (vs ++ us) ys ≡ onto us (onto vs ys)
  onto-++ []       us ys = refl
  onto-++ (v ∷ vs) us ys = onto-++ vs us (v ∷ ys)

  paused-hold : (us : List A) (s : Search A) → paused (hold us s) ≡ ((onto us [] ++ fst (paused s)) , snd (paused s))
  paused-hold us (search′ g (state vs ps ws)) = cong (_, session ps ws) (trans (onto-++ vs us []) (sym (onto-[] us (onto vs []))))

------------------------------------------------------------------------
-- So many transitions of a session: the answers, and what is left

stepped : Nat → Session A → List A × Session A
stepped T s = paused (ticks by-one T (resumed s))

stepped-+ : (T U : Nat) (s : Session A) → stepped (T + U) s ≡ ((fst (stepped T s) ++ fst (stepped U (snd (stepped T s)))) , snd (stepped U (snd (stepped T s))))
stepped-+ T U s =
  trans (cong paused (trans (ticks-+ T U (resumed s)) (trans (cong (ticks by-one U) (held x (ticks-gap T (resumed s)))) (ticks-hold U (latest (now′ x)) (resumed (snd (paused x)))))))
    (paused-hold (latest (now′ x)) (ticks by-one U (resumed (snd (paused x)))))
  where x = ticks by-one T (resumed s)

-- The transitions that requests make.
used-by : Request → Session A → Nat
used-by (k answers-within q) s = used (ask-is by-one k q (resumed s))

spent : List Request → Session A → Nat
spent []       s = zero
spent (r ∷ rs) s = used-by r s + spent rs (snd (more r s))

more-is-stepped : (r : Request) (s : Session A) → more r s ≡ stepped (used-by r s) s
more-is-stepped (k answers-within q) s = trans (more-is k q s) (cong paused (after (ask-is by-one k q (resumed s))))

serve-is : (rs : List Request) (s : Session A) → serve rs s ≡ stepped (spent rs s) s
serve-is []       s = refl
serve-is (r ∷ rs) s = trans (on (more r s) (stepped (used-by r s) s) (more-is-stepped r s)) (sym (stepped-+ (used-by r s) (spent rs (snd (more r s))) s))
  where
  on : (a b : List _ × Session _) → a ≡ b → serve-on rs a ≡ ((fst b ++ fst (stepped (spent rs (snd a)) (snd b))) , snd (stepped (spent rs (snd a)) (snd b)))
  on (vs , s′) .(vs , s′) refl = cong (λ r → (vs ++ fst r) , snd r) (serve-is rs s′)

-- Never more than the quotas together.
quotas : List Request → Nat
quotas []                          = zero
quotas ((_ answers-within q) ∷ rs) = q + quotas rs

spent-within : (rs : List Request) (s : Session A) → spent rs s ≤ quotas rs
spent-within []                          s = tt
spent-within ((k answers-within q) ∷ rs) s = ≤-both (used-by (k answers-within q) s) q (spent rs (snd (more (k answers-within q) s))) (quotas rs)
  (within (ask-is by-one k q (resumed s))) (spent-within rs (snd (more (k answers-within q) s)))

------------------------------------------------------------------------
-- Counting the answers

private
  found : Search A → Nat
  found s = length (latest (now′ s))

  length-onto : (vs ys : List A) → length (onto vs ys) ≡ length vs + length ys
  length-onto []       ys = refl
  length-onto (v ∷ vs) ys = trans (length-onto vs (v ∷ ys)) (+-suc (length vs) (length ys))

  counted : (s : Search A) → length (fst (paused s)) ≡ found s
  counted (search′ g (state vs ps ws)) = trans (length-onto vs []) (+-zero (length vs))

  as-many : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
          → length (latest (advanceC d vs ws n δ i l r k)) ≡ length vs
  as-many (just false) vs ws n       δ i l r k = refl
  as-many (just true)  vs ws n       δ i l r k = refl
  as-many nothing      vs ws zero    δ i l r k = refl
  as-many nothing      vs ws (suc n) δ i l r k = refl

  tick-keeps : (s : Search A) → found s ≤ found (tick by-one s)
  tick-keeps (search′ g (state vs [] []))                            = ≤-refl (length vs)
  tick-keeps (search′ g (state vs [] (w ∷ ws)))                      = ≤-refl (length vs)
  tick-keeps (search′ g (state vs (item n δ (ret v) ∷ k) ws))        = ≤-suc (length vs) (length vs) (≤-refl (length vs))
  tick-keeps (search′ g (state vs (item n δ (choice i l r) ∷ k) ws)) = ≤-is (sym (as-many (decided i δ) vs ws n δ i l r k))
  tick-keeps (search′ g (state vs (item n δ fail ∷ k) ws))           = ≤-refl (length vs)

  ticks-keep : (T : Nat) (s : Search A) → found s ≤ found (ticks by-one T s)
  ticks-keep zero    s = ≤-refl (found s)
  ticks-keep (suc T) s = ≤-trans (found s) (found (tick by-one s)) (found (ticks by-one T (tick by-one s))) (tick-keeps s) (ticks-keep T (tick by-one s))

  later-has : (T U : Nat) (s : Search A) → T ≤ U → found (ticks by-one T s) ≤ found (ticks by-one U s)
  later-has T U s p = let d , e = remaining T U p in
    subst (λ r → found (ticks by-one T s) ≤ found r) (trans (sym (ticks-+ T d s)) (cong (λ U → ticks by-one U s) (sym e))) (ticks-keep d (ticks by-one T s))

  -- `ask` stops at the last answer that was wanted.
  no-more : (k q : Nat) (s : Search A) → found (ask by-one k q s) ≤ k + found s
  no-more zero    q       s                                       = ≤-refl (found s)
  no-more (suc k) zero    s                                       = ≤-both zero (suc k) (found s) (found s) tt (≤-refl (found s))
  no-more (suc k) (suc q) (search′ g (state vs [] []))            = ≤-both zero (suc k) (length vs) (length vs) tt (≤-refl (length vs))
  no-more (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))    = no-more (suc k) q (search′ (by-one g) (state vs (opened g ws []) []))
  no-more (suc k) (suc q) (search′ g (state vs (item n δ (ret v) ∷ p) ws)) =
    subst (found (ask by-one k q (search′ g (state (v ∷ vs) p ws))) ≤_) (+-suc k (length vs)) (no-more k q (search′ g (state (v ∷ vs) p ws)))
  no-more (suc k) (suc q) (search′ g (state vs (item n δ (choice i l r) ∷ p) ws)) =
    subst (λ m → found (ask by-one (suc k) q (search′ g (advanceC (decided i δ) vs ws n δ i l r p))) ≤ suc k + m) (as-many (decided i δ) vs ws n δ i l r p)
      (no-more (suc k) q (search′ g (advanceC (decided i δ) vs ws n δ i l r p)))
  no-more (suc k) (suc q) (search′ g (state vs (item n δ fail ∷ p) ws)) = no-more (suc k) q (search′ g (state vs p ws))

at-most : (k q : Nat) (s : Session A) → length (fst (more (k answers-within q) s)) ≤ k
at-most k q s = subst (_≤ k) (sym (trans (cong (λ r → length (fst r)) (more-is k q s)) (counted (ask by-one k q (resumed s)))))
  (subst (found (ask by-one k q (resumed s)) ≤_) (+-zero k) (no-more k q (resumed s)))

------------------------------------------------------------------------
-- One request for all

in-one : (T : Nat) (s : Session A) → more (suc (length (fst (stepped T s))) answers-within T) s ≡ stepped T s
in-one T s = trans (more-is (suc n) T s) (cong paused (by (ending a)))
  where
  n = length (fst (stepped T s))
  a = ask-is by-one (suc n) T (resumed s)
  by : (found (ask by-one (suc n) T (resumed s)) ≡ suc n + 0) ⊎ (ask by-one (suc n) T (resumed s) ≡ ticks by-one T (resumed s)) → ask by-one (suc n) T (resumed s) ≡ ticks by-one T (resumed s)
  by (inr e) = e
  by (inl e) = ⊥-elim (one-too-many n (subst (_≤ n) (trans (cong found (sym (after a))) (trans e (+-zero (suc n))))
    (subst (found (ticks by-one (used a) (resumed s)) ≤_) (sym (counted (ticks by-one T (resumed s)))) (later-has (used a) T (resumed s) (within a)))))

-- To ask only for the number of answers is enough to find them again, if the quota isn't smaller.
as-many-again : (T q : Nat) (s : Session A) → T ≤ q → length (fst (more (length (fst (stepped T s)) answers-within q) s)) ≡ length (fst (stepped T s))
as-many-again T q s p = trans (trans (cong (λ r → length (fst r)) (more-is n q s)) (counted (ask by-one n q (resumed s)))) (by (ending (ask-is by-one n q (resumed s))))
  where
  n = length (fst (stepped T s))
  by : (found (ask by-one n q (resumed s)) ≡ n + 0) ⊎ (ask by-one n q (resumed s) ≡ ticks by-one q (resumed s)) → found (ask by-one n q (resumed s)) ≡ n
  by (inl e) = trans e (+-zero n)
  by (inr e) = ≤-antisym _ n (subst (found (ask by-one n q (resumed s)) ≤_) (+-zero n) (no-more n q (resumed s)))
    (subst (λ r → n ≤ found r) (sym e) (subst (_≤ found (ticks by-one q (resumed s))) (sym (counted (ticks by-one T (resumed s)))) (later-has T q (resumed s) p)))
