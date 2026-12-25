{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17A, a client that stops anywhere. `line` lists all answers that are still to be
-- handed over: those held, those of this round, and those of m rounds more. A transition
-- leaves it as it is, and a new round only uses one of the m. So whatever the requests
-- are, also some that end within a round, what the client was given is a beginning of one
-- list, the sorted one of `Order`.
module CA17A.Prefix where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Fuel using (need)
open import CA11F.Machine using (Item; item; onto)
open import CA11F.Meaning using (++-assoc; ++-[]; onto-[])
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Counts using (last-limit)
open import CA14G.Demand using (opening; requests; given; ticks; Done; ask-is; used; after)
open import CA14G.Rounds using (keeping; expected; keeping-is; module Kept; Empty)
open import CA17A.Sorting using (map; sort)
open import CA17A.Order
open Keep

private variable
  A : Set

-- The steps of the limit after m new rounds, when the first of them is g.
growth : (Nat → Nat) → Nat → Nat → List Nat
growth grow zero    g = []
growth grow (suc m) g = g ∷ growth grow m (grow g)

module _ {A : Set} (grow : Nat → Nat) where

  -- What m more rounds find below the choices that wait, listed from left to right.
  future : Nat → Nat → List (Waiting A) → List A
  future zero    g ws = []
  future (suc m) g ws = found (sides g ws) ++ future m (grow g) (left-by (sides g ws))

  line : Nat → Search A → List A
  line m (search′ g σ) = Kept.answered σ ++ future m g (Kept.waiting σ)

  private
    _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
    refl ⊹ refl = refl

    future-none : (m g : Nat) → future m g [] ≡ []
    future-none zero    g = refl
    future-none (suc m) g = future-none m (grow g)

    -- A transition within a round.
    same-line : (m g : Nat) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
              → line m (search′ g (state vs (item n δ t ∷ k) ws)) ≡ line m (search′ g (advance vs ws n δ t k))
    same-line m g vs ws n δ t k = sym (Kept.advance-answered vs ws n δ t k ⊹ cong (future m g) (Kept.advance-waiting vs ws n δ t k))

    -- A new round.
    next-line : (m g : Nat) (vs : List A) (ws : List (Waiting A))
              → line (suc m) (search′ g (state vs [] ws)) ≡ line m (search′ (grow g) (state vs (opened g ws []) []))
    next-line m g vs ws = trans (sym (++-assoc (onto vs []) (found (sides g (onto ws []))) _))
      ((trans (cong (λ k → onto vs [] ++ found k) (sym (Kept.opened-sides g ws []))) (onto-[] vs (found (opened g ws []))))
        ⊹ cong (λ k → future m (grow g) (left-by k)) (sym (Kept.opened-sides g ws [])))

    +-suc : (m n : Nat) → suc (m + n) ≡ m + suc n
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

    +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    +-assoc zero    b c = refl
    +-assoc (suc a) b c = cong suc (+-assoc a b c)

  -- Any number of transitions, through any number of rounds. Of the q rounds put aside
  -- for them, j aren't used.
  ticks-line : (q m : Nat) (s : Search A) → Σ Nat λ j → line (q + m) s ≡ line (j + m) (ticks grow q s)
  ticks-line zero    m s = 0 , refl
  ticks-line (suc q) m s@(search′ g (state vs [] [])) = let j , e = ticks-line q (suc m) s in
    suc j , trans (cong (λ p → line p s) (+-suc q m)) (trans e (cong (λ p → line p (ticks grow q s)) (sym (+-suc j m))))
  ticks-line (suc q) m (search′ g (state vs [] ws@(_ ∷ _))) = let j , e = ticks-line q m _ in
    j , trans (next-line (q + m) g vs ws) e
  ticks-line (suc q) m (search′ g (state vs (item n δ t ∷ k) ws)) = let j , e = ticks-line q (suc m) s in
    suc j , trans (same-line (suc q + m) g vs ws n δ t k) (trans (cong (λ p → line p s) (+-suc q m)) (trans e (cong (λ p → line p (ticks grow q s)) (sym (+-suc j m)))))
    where s = search′ g (advance vs ws n δ t k)

  -- What is held is handed over, and then the rest of the line is what remains.
  collect-line : (m g : Nat) (σ : State A) → line m (search′ g σ) ≡ fst (collect σ) ++ line m (search′ g (snd (collect σ)))
  collect-line m g (state vs k ws) = trans (cong (_++ future m g (onto ws (left-by k))) (sym (onto-[] vs (found k)))) (++-assoc (onto vs []) (found k) _)

  -- The transitions that a list of requests takes.
  spent : List (Nat × Nat) → Search A → Nat
  spent []             s = 0
  spent ((k , q) ∷ qs) s = used (ask-is grow k q s) + spent qs (search′ (gap a) (snd (collect (now′ a))))
    where a = ask grow k q s

  requests-line : (qs : List (Nat × Nat)) (m : Nat) (s : Search A)
                → Σ Nat λ m′ → line (spent qs s + m) s ≡ given (fst (requests grow qs s)) ++ line m′ (snd (requests grow qs s))
  requests-line []             m s = m , refl
  requests-line ((k , q) ∷ qs) m s = m′ ,
    trans (cong (λ p → line p s) (+-assoc u w m)) (trans e (trans (cong (line (j + (w + m))) (sym (after (ask-is grow k q s))))
      (trans (collect-line (j + (w + m)) (gap a) (now′ a)) (trans (cong (fst (collect (now′ a)) ++_) (trans (cong (λ p → line p b) (exchange j w m)) f))
        (sym (++-assoc (fst (collect (now′ a))) (given (fst (requests grow qs b))) _))))))
    where
    a = ask grow k q s
    b = search′ (gap a) (snd (collect (now′ a)))
    u = used (ask-is grow k q s)
    w = spent qs b
    ticked = ticks-line u (w + m) s
    j = fst ticked
    e = snd ticked
    onward = requests-line qs (j + m) b
    m′ = fst onward
    f = snd onward
    exchange : (j w m : Nat) → j + (w + m) ≡ w + (j + m)
    exchange zero    w m = refl
    exchange (suc j) w m = trans (cong suc (exchange j w m)) (+-suc w (j + m))

------------------------------------------------------------------------
-- From the root, the line is what the rounds return

module _ {A : Set} (grow : Nat → Nat) (δ : Decisions) (t : Tree A) where

  private
    future-is : (m n g : Nat) → future grow m g (defer n δ t) ≡ emitted (expected δ t n (growth grow m g))
    future-is zero    n g = refl
    future-is (suc m) n g = joined (below n g δ t) (trans (cong (future grow m (grow g)) (deeper n g δ t)) (future-is m (n + suc g) (grow g)))
      where
      joined : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
      joined refl refl = refl

  line-is : (m n g : Nat) → line grow m (opening n g δ t) ≡ emitted (keeping δ t n (growth grow m g))
  line-is m n g = trans (joined (++-[] (answers (search n δ t))) (trans (cong (future grow m g) (++-[] (defer n δ t))) (future-is m n g)))
    (cong emitted (sym (keeping-is δ t n (growth grow m g))))
    where
    joined : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
    joined refl refl = refl

  module _ (n g : Nat) (qs : List (Nat × Nat)) where

    private
      end = snd (requests grow qs (opening n g δ t))
      out = given (fst (requests grow qs (opening n g δ t)))
      rounds : Nat → Nat
      rounds m = spent grow qs (opening n g δ t) + m

    -- Any growth of the limit. The number m is free, so it can be as many rounds as one wants.
    prefix : (m : Nat) → Σ (List A) λ more
           → map fst (sort (λ o → landing n (growth grow (rounds m) g) (cost δ t o)) (reached δ t (last-limit n (growth grow (rounds m) g)))) ≡ out ++ more
    prefix m = let m′ , e = requests-line grow qs m (opening n g δ t) in line grow m′ end ,
      trans (cong (map fst) (sym (order δ t n (growth grow (rounds m) g))))
        (trans (sym (returned-values δ t n (growth grow (rounds m) g))) (trans (sym (line-is (rounds m) n g)) e))

------------------------------------------------------------------------
-- Steps of one

by-one : Nat → Nat
by-one g = g

module _ {A : Set} (δ : Decisions) (t : Tree A) (b : Nat) (qs : List (Nat × Nat)) where

  private
    end = snd (requests by-one qs (opening b 0 δ t))
    out = given (fst (requests by-one qs (opening b 0 δ t)))

    growth-steps : (m : Nat) → growth by-one m 0 ≡ steps m
    growth-steps zero    = refl
    growth-steps (suc m) = cong (0 ∷_) (growth-steps m)

    enough : (s b d : Nat) → d ≤ b + (s + d)
    enough zero    zero    d = ≤-refl d
    enough zero    (suc b) d = ≤-suc d (b + d) (enough zero b d)
    enough (suc s) zero    d = ≤-suc d (s + d) (enough s zero d)
    enough (suc s) (suc b) d = ≤-suc d (b + suc (s + d)) (enough (suc s) b d)

    m = need δ t
    r = spent by-one qs (opening b 0 δ t) + m

    at-end : Σ Nat λ m′ → map fst (sort (λ o → max b (cost δ t o)) (successes δ t)) ≡ out ++ line by-one m′ end
    at-end = let m′ , e = requests-line by-one qs m (opening b 0 δ t) in m′ ,
      trans (cong (map fst) (sym (whole-order δ t b r (enough (spent by-one qs (opening b 0 δ t)) b m))))
        (trans (sym (returned-values δ t b (steps r))) (trans (cong (λ gs → emitted (keeping δ t b gs)) (sym (growth-steps r))) (trans (sym (line-is by-one δ t r b 0)) e)))

  -- Whatever was asked for so far, the client has a beginning of the one sorted list.
  unit-prefix : Σ (List A) λ more → map fst (sort (λ o → max b (cost δ t o)) (successes δ t)) ≡ out ++ more
  unit-prefix = line by-one (fst at-end) end , snd at-end

  -- And all of it when nothing is left.
  unit-complete : Empty (latest (now′ end)) → Done (now′ end) → out ≡ map fst (sort (λ o → max b (cost δ t o)) (successes δ t))
  unit-complete e d = sym (trans (snd at-end) (trans (cong (out ++_) (none-left (fst at-end) end e d)) (++-[] out)))
    where
    none-left : (m : Nat) (s : Search A) → Empty (latest (now′ s)) → Done (now′ s) → line by-one m s ≡ []
    none-left zero    (search′ g (state [] [] [])) e d = refl
    none-left (suc m) (search′ g (state [] [] [])) e d = none-left m (search′ g (state [] [] [])) e d
