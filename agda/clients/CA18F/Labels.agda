{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F, the same with labelled answers. Equal values could change places unseen, so
-- each answer gets the branches that lead to it (CA17A's `marked`). The search can't tell:
-- on the labelled tree it pauses at the same places, with the same phases, and without
-- the labels the replies are those of the tree. This holds for any change of the answers.
module CA18F.Labels where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11F.Machine using (onto)
open import CA14G.Machine using (module Keep)
open import CA17A.Sorting using (map)
open import CA17A.Words using (Word; marked; change; change-mark; mark-nothing)
import CA17B.Asked as BA
import CA17D.Machine as C
open import CA18F.Machine
open import CA18F.Replies
open import CA18F.Same

module _ {A B : Set} (f : A → B) where

  itemᶠ : Item A → Item B
  itemᶠ (item n t x) = item n t (change f x)

  waitingᶠ : Waiting A → Waiting B
  waitingᶠ (waits t i l r) = waits t i (change f l) (change f r)

  oldᶠ : C.State A → C.State B
  oldᶠ (C.state vs k ws) = C.state (map f vs) (map itemᶠ k) (map waitingᶠ ws)

  stateᶠ : State A → State B
  stateᶠ (searching vs k ws)   = searching (map f vs) (map itemᶠ k) (map waitingᶠ ws)
  stateᶠ (opening g vs ws i k) = opening g (map f vs) (map waitingᶠ ws) (itemᶠ i) (map itemᶠ k)

  searchᶠ : Search A → Search B
  searchᶠ (search′ g σ) = search′ g (stateᶠ σ)

  replyᶠ : Reply A → Reply B
  replyᶠ (reply vs p) = reply (map f vs) p

  advance-change  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (t : Trie Bool) (x : Tree A) (k : List (Item A))
                  → C.advance (map f vs) (map waitingᶠ ws) n t (change f x) (map itemᶠ k) ≡ oldᶠ (C.advance vs ws n t x k)
  advanceC-change : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (t : Trie Bool) (i : ID) (l r : Tree A) (k : List (Item A))
                  → C.advanceC d (map f vs) (map waitingᶠ ws) n t i (change f l) (change f r) (map itemᶠ k) ≡ oldᶠ (C.advanceC d vs ws n t i l r k)
  advance-change vs ws n t (ret _)        k = refl
  advance-change vs ws n t (choice i l r) k = advanceC-change (at t i) vs ws n t i l r k
  advance-change vs ws n t fail           k = refl
  advanceC-change (just false) vs ws n       t i l r k = refl
  advanceC-change (just true)  vs ws n       t i l r k = refl
  advanceC-change nothing      vs ws zero    t i l r k = refl
  advanceC-change nothing      vs ws (suc n) t i l r k = refl

  step-change : (σ : State A) → step (stateᶠ σ) ≡ stateᶠ (step σ)
  step-change (searching vs [] ws)                      = refl
  step-change (searching vs (item n t x ∷ k) ws)        = cong lift (advance-change vs ws n t x k)
  step-change (opening g vs (waits t i l r ∷ ws) j k)   = refl
  step-change (opening g vs [] j k)                     = refl

  phase-change : (σ : State A) → phase (stateᶠ σ) ≡ phase σ
  phase-change (searching _ [] [])      = refl
  phase-change (searching _ [] (_ ∷ _)) = refl
  phase-change (searching _ (_ ∷ _) _)  = refl
  phase-change (opening _ _ _ _ _)      = refl

  tick-change : (grow : Nat → Nat) (s : Search A) → tick grow (searchᶠ s) ≡ searchᶠ (tick grow s)
  tick-change grow (search′ g (searching vs [] []))                   = refl
  tick-change grow (search′ g (searching vs [] (waits _ _ _ _ ∷ ws))) = refl
  tick-change grow (search′ g σ@(searching _ (_ ∷ _) _))              = cong (search′ g) (step-change σ)
  tick-change grow (search′ g σ@(opening _ _ _ _ _))                  = cong (search′ g) (step-change σ)

  private
    still-change : (x : Tree A) (k : Nat) → Keep.still (change f x) k ≡ Keep.still x k
    still-change (ret _)        k = refl
    still-change (choice _ _ _) k = refl
    still-change fail           k = refl

    onto-change : (vs ys : List A) → onto (map f vs) (map f ys) ≡ map f (onto vs ys)
    onto-change []       ys = refl
    onto-change (v ∷ vs) ys = onto-change vs (v ∷ ys)

    held-change : (s : Search A) → latest (now′ (searchᶠ s)) ≡ map f (latest (now′ s))
    held-change (search′ _ (searching _ _ _))   = refl
    held-change (search′ _ (opening _ _ _ _ _)) = refl

    taken-change : (s : Search A) → without′ (searchᶠ s) ≡ searchᶠ (without′ s)
    taken-change (search′ _ (searching _ _ _))   = refl
    taken-change (search′ _ (opening _ _ _ _ _)) = refl

    reply≡ : {xs ys : List B} {p q : Phase} → xs ≡ ys → p ≡ q → reply xs p ≡ reply ys q
    reply≡ refl refl = refl

    _∷≡_ : {X : Set} {x y : X} {xs ys : List X} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    refl ∷≡ refl = refl

  ask-change : (grow : Nat → Nat) (k q : Nat) (s : Search A) → ask grow k q (searchᶠ s) ≡ searchᶠ (ask grow k q s)
  ask-change grow zero    q       s                                                     = refl
  ask-change grow (suc k) zero    s                                                     = refl
  ask-change grow (suc k) (suc q) (search′ _ (searching _ [] []))                       = refl
  ask-change grow (suc k) (suc q) s@(search′ _ (searching _ [] (_ ∷ _)))                = trans (cong (ask grow (suc k) q) (tick-change grow s)) (ask-change grow (suc k) q (tick grow s))
  ask-change grow (suc k) (suc q) s@(search′ _ (searching _ (item _ _ x ∷ _) _))        =
    trans (cong (λ j → ask grow j q (tick grow (searchᶠ s))) (still-change x k))
      (trans (cong (ask grow (Keep.still x k) q) (tick-change grow s)) (ask-change grow (Keep.still x k) q (tick grow s)))
  ask-change grow (suc k) (suc q) s@(search′ _ (opening _ _ _ _ _))                     = trans (cong (ask grow (suc k) q) (tick-change grow s)) (ask-change grow (suc k) q (tick grow s))

  replies-change : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A) → fst (replies grow qs (searchᶠ s)) ≡ map replyᶠ (fst (replies grow qs s))
  replies-change grow []             s = refl
  replies-change grow ((k , q) ∷ qs) s = trans (cong (λ a → fst (Client.answered (tries grow B) qs a)) (ask-change grow k q s))
    (reply≡ (trans (cong (λ vs → onto vs []) (held-change a)) (onto-change (latest (now′ a)) [])) (phase-change (now′ a))
      ∷≡ trans (cong (λ s → fst (replies grow qs s)) (taken-change a)) (replies-change grow qs (without′ a)))
    where a = ask grow k q s

------------------------------------------------------------------------
-- Labels: the word of branches to each answer

module _ {A : Set} (grow : Nat → Nat) (n g : Nat) (x : Tree A) (qs : List (Nat × Nat)) where

  labelled : List (Reply (Word × A))
  labelled = fst (replies grow qs (opening-search n g (marked x)))

  labelledᴸ : List (Reply (Word × A))
  labelledᴸ = fst (repliesᴸ grow qs (BA.opening-search n g [] (marked x)))

  -- Equal answers from different branches are told apart, and both kinds of store give
  -- the same ones, in the same replies, with the same phases.
  same-labelled : labelled ≡ labelledᴸ
  same-labelled = from-root grow n g (marked x) qs

  -- The labels change nothing.
  unlabelled : map (replyᶠ snd) labelled ≡ fst (replies grow qs (opening-search n g x))
  unlabelled = trans (sym (replies-change snd grow qs (opening-search n g (marked x))))
    (cong (λ x → fst (replies grow qs (opening-search n g x))) (trans (change-mark snd _,_ x) (mark-nothing x)))
