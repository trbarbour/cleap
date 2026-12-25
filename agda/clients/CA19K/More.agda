{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K, what more microsteps than needed do to a reply. A request with q + e
-- microsteps is the one with q, and then one for the answers still wanted with e. So the
-- excess is harmless if nothing is wanted any more or the search is at its end.
module CA19K.More where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime
open import CA14G.Machine using (module Keep)
import CA17D.Machine as C
open import CA11C.Compressed using (Trie; at)
open import CA11F.Machine using (length; onto)
open import CA17D.Same as Old using (_≈ˢ_)
open import CA18F.Machine
open import CA18F.Replies using (Reply; reply; chunk; stage)
open import CA18F.Atomic using (liftˢ; stretched; stretched≤; ask-stretched)

private variable
  A : Set

-- How many answers are still wanted after the request
wanted : (Nat → Nat) → (k q : Nat) → Search A → Nat
wanted grow zero    q       s                                              = zero
wanted grow (suc k) zero    s                                              = suc k
wanted grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = suc k
wanted grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))         = wanted grow (suc k) q (tick grow s)
wanted grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ x ∷ _) _)) = wanted grow (Keep.still x k) q (tick grow s)
wanted grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))              = wanted grow (suc k) q (tick grow s)

private
  at-end : (grow : Nat → Nat) (k e g : Nat) (vs : List A) → ask grow k e (search′ g (searching vs [] [])) ≡ search′ g (searching vs [] [])
  at-end grow zero    e       g vs = refl
  at-end grow (suc k) zero    g vs = refl
  at-end grow (suc k) (suc e) g vs = refl

ask-more : (grow : Nat → Nat) (k q e : Nat) (s : Search A) → ask grow k (q + e) s ≡ ask grow (wanted grow k q s) e (ask grow k q s)
ask-more grow zero    q       e s                                              = refl
ask-more grow (suc k) zero    e s                                              = refl
ask-more grow (suc k) (suc q) e s@(search′ g (searching vs [] []))             = sym (at-end grow (suc k) e g vs)
ask-more grow (suc k) (suc q) e s@(search′ g (searching _ [] (_ ∷ _)))         = ask-more grow (suc k) q e (tick grow s)
ask-more grow (suc k) (suc q) e s@(search′ g (searching _ (item _ _ x ∷ _) _)) = ask-more grow (Keep.still x k) q e (tick grow s)
ask-more grow (suc k) (suc q) e s@(search′ g (opening _ _ _ _ _))              = ask-more grow (suc k) q e (tick grow s)

-- Nothing is left to search
Ended : Search A → Set
Ended (search′ _ (searching _ [] [])) = ⊤
Ended _                               = ⊥

Settled : (Nat → Nat) → (k q : Nat) → Search A → Set
Settled grow k q s = (wanted grow k q s ≡ zero) ⊎ Ended (ask grow k q s)

harmless : (grow : Nat → Nat) (k q e : Nat) (s : Search A) → Settled grow k q s → ask grow k (q + e) s ≡ ask grow k q s
harmless grow k q e s (inl p) = trans (ask-more grow k q e s) (cong (λ j → ask grow j e (ask grow k q s)) p)
harmless grow k q e s (inr p) = trans (ask-more grow k q e s) (stays (ask grow k q s) p)
  where
  stays : (r : Search _) → Ended r → ask grow (wanted grow k q s) e r ≡ r
  stays (search′ g (searching vs [] [])) _ = at-end grow (wanted grow k q s) e g vs

private
  assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  assoc []       ys zs = refl
  assoc (v ∷ xs) ys zs = cong (v ∷_) (assoc xs ys zs)

  decided-adds : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (t : Trie Bool) (i : ID) (l u : Tree A) (r : List (Item A))
               → C.latest (C.advanceC d vs ws n t i l u r) ≡ vs
  decided-adds (just false) vs ws n       t i l u r = refl
  decided-adds (just true)  vs ws n       t i l u r = refl
  decided-adds nothing      vs ws zero    t i l u r = refl
  decided-adds nothing      vs ws (suc n) t i l u r = refl

  step-adds : (vs : List A) (ws : List (Waiting A)) (n : Nat) (t : Trie Bool) (x : Tree A) (r : List (Item A)) → Σ (List A) λ ys → C.latest (C.advance vs ws n t x r) ≡ ys ++ vs
  step-adds vs ws n t (ret v)        r = v ∷ [] , refl
  step-adds vs ws n t (choice i l u) r = [] , decided-adds (at t i) vs ws n t i l u r
  step-adds vs ws n t fail           r = [] , refl

-- Answers are only added. What the excess adds is all by which the answers differ.
added : (grow : Nat → Nat) (k q : Nat) (s : Search A) → Σ (List A) λ xs → latest (now′ (ask grow k q s)) ≡ xs ++ latest (now′ s)
added grow zero    q       s                                              = [] , refl
added grow (suc k) zero    s                                              = [] , refl
added grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = [] , refl
added grow (suc k) (suc q) s@(search′ g (searching vs [] (waits _ _ _ _ ∷ _))) = added grow (suc k) q (tick grow s)
added grow (suc k) (suc q) s@(search′ g (opening _ _ [] _ _))             = added grow (suc k) q (tick grow s)
added grow (suc k) (suc q) s@(search′ g (opening _ _ (waits _ _ _ _ ∷ _) _ _)) = added grow (suc k) q (tick grow s)
added grow (suc k) (suc q) s@(search′ g (searching vs (item n t x ∷ r) ws)) = more (step-adds vs ws n t x r) (added grow (Keep.still x k) q (tick grow s))
  where
  more : Σ (List _) (λ ys → C.latest (C.advance vs ws n t x r) ≡ ys ++ vs)
       → Σ (List _) (λ xs → latest (now′ (ask grow (Keep.still x k) q (tick grow s))) ≡ xs ++ C.latest (C.advance vs ws n t x r))
       → Σ (List _) λ xs → latest (now′ (ask grow (suc k) (suc q) s)) ≡ xs ++ vs
  more (ys , p) (xs , e) = xs ++ ys , trans e (trans (cong (xs ++_) p) (sym (assoc xs ys vs)))

------------------------------------------------------------------------
-- Exactly when a reply stays as it is: the excess adds no answer, and leaves the phase.

reply-of : Search A → Reply A
reply-of s = reply (onto (latest (now′ s)) []) (phase (now′ s))

private
  right-end : (xs : List A) → xs ++ [] ≡ xs
  right-end []       = refl
  right-end (v ∷ xs) = cong (v ∷_) (right-end xs)

  back : (vs ws us : List A) → onto (onto vs ws) us ≡ onto ws (vs ++ us)
  back []       ws us = refl
  back (v ∷ vs) ws us = back vs (v ∷ ws) us

  onto-injective : (vs ws : List A) → onto vs [] ≡ onto ws [] → vs ≡ ws
  onto-injective vs ws p = trans (sym (trans (back vs [] []) (right-end vs))) (trans (cong (λ zs → onto zs []) p) (trans (back ws [] []) (right-end ws)))

  more-than : (n : Nat) (xs ys : List A) → length ys ≡ suc n + (length xs + length ys) → ⊥
  more-than n xs ys p = never (n + length xs) (length ys) (trans p (cong suc (sym (plus-assoc n (length xs) (length ys)))))
    where
    plus-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    plus-assoc zero    b c = refl
    plus-assoc (suc a) b c = cong suc (plus-assoc a b c)
    plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    plus-suc zero    b = refl
    plus-suc (suc a) b = cong suc (plus-suc a b)
    less : Nat → Nat
    less zero    = zero
    less (suc a) = a
    never : (a b : Nat) → b ≡ suc (a + b) → ⊥
    never a zero    ()
    never a (suc b) q = never a b (cong less (trans q (cong suc (plus-suc a b))))

  length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (v ∷ xs) ys = cong suc (length-++ xs ys)

  none-added : (xs ys : List A) → ys ≡ xs ++ ys → xs ≡ []
  none-added []       ys p = refl
  none-added (v ∷ xs) ys p with () ← more-than 0 xs ys (trans (cong length p) (cong suc (length-++ xs ys)))

module _ (grow : Nat → Nat) (k q e : Nat) (s : Search A) where
  private
    reached onward : Search A
    reached = ask grow k q s
    onward  = ask grow (wanted grow k q s) e reached

  Unseen : Set _
  Unseen = (fst (added grow (wanted grow k q s) e reached) ≡ []) × (phase (now′ onward) ≡ phase (now′ reached))

  same-if : Unseen → reply-of (ask grow k (q + e) s) ≡ reply-of reached
  same-if (none , same) = trans (cong reply-of (ask-more grow k q e s))
    (trans (cong (reply _) same) (cong (λ vs → reply (onto vs []) (phase (now′ reached)))
      (trans (snd (added grow (wanted grow k q s) e reached)) (cong (_++ latest (now′ reached)) none))))

  only-if : reply-of (ask grow k (q + e) s) ≡ reply-of reached → Unseen
  only-if p = none-added _ (latest (now′ reached)) (trans (sym kept) (snd (added grow (wanted grow k q s) e reached))) , cong stage onward-same
    where
    onward-same : reply-of onward ≡ reply-of reached
    onward-same = trans (cong reply-of (sym (ask-more grow k q e s))) p
    kept : latest (now′ onward) ≡ latest (now′ reached)
    kept = onto-injective _ _ (cong chunk onward-same)

------------------------------------------------------------------------
-- The older search, which opens all that waits in one transition. For r transitions there,
-- `bound r s` microsteps are always enough. They can be too many.

bound : Nat → C.Search A → Nat
bound r s = (r + r) + length (C.later (C.now′ s))

private
  excess : (a b : Nat) → a ≤ b → Σ Nat λ e → b ≡ a + e
  excess zero    b       p = b , refl
  excess (suc a) (suc b) p = let e , q = excess a b p in e , cong suc q

-- Spending the bound gives the older reply if that request got all it wanted, or came to
-- the end of the search.
bound-harmless : (grow : Nat → Nat) (k r : Nat) (s : C.Search A) (s′ : Keep.Search A) → s ≈ˢ s′
               → Settled grow k (stretched grow r s) (liftˢ s) → ask grow k (bound r s) (liftˢ s) ≡ liftˢ (C.ask grow k r s)
bound-harmless grow k r s s′ a h = let e , p = excess (stretched grow r s) (bound r s) (stretched≤ grow r s s′ a) in
  trans (cong (λ q → ask grow k q (liftˢ s)) p) (trans (harmless grow k (stretched grow r s) e (liftˢ s) h) (ask-stretched grow k r s))

-- What it does in every case: the older request, and then one more for what is wanted.
bound-is : (grow : Nat → Nat) (k r : Nat) (s : C.Search A) (s′ : Keep.Search A) → s ≈ˢ s′
         → Σ Nat λ e → (bound r s ≡ stretched grow r s + e)
           × (ask grow k (bound r s) (liftˢ s) ≡ ask grow (wanted grow k (stretched grow r s) (liftˢ s)) e (liftˢ (C.ask grow k r s)))
bound-is grow k r s s′ a = let e , p = excess (stretched grow r s) (bound r s) (stretched≤ grow r s s′ a) in e , p ,
  trans (cong (λ q → ask grow k q (liftˢ s)) p)
    (trans (ask-more grow k (stretched grow r s) e (liftˢ s)) (cong (ask grow (wanted grow k (stretched grow r s) (liftˢ s)) e) (ask-stretched grow k r s)))
