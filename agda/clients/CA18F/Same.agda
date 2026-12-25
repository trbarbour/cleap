{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F, the theorem: at equal quotas of microsteps, the search with compressed
-- stores and CA17B's with lists are at the same place, wherever they pause. Untouched
-- choices correspond one by one, and so do the items that are ready. Hence every reply is
-- equal, with its phase. The premise is that the two states correspond, and all that
-- begin at a root do.
module CA18F.Same where

open import Kics.Base
open import Kics.Bag using (cong; subst)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; put)
open import CA11C.Agreement using (_≃_; left-successor; right-successor) renaming (start to nothing-decided)
open import CA11F.Machine as F using (onto)
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine as L using (module Keep)
import CA17B.Machine as B
import CA17D.Machine as C
import CA17B.Asked as BA
open import CA17D.Same as Old using (_∼ʷ_)
open import CA18F.Machine
open import CA18F.Replies

private variable
  A : Set

------------------------------------------------------------------------
-- The relation: `∼` for what is ready, `∼ʷ` for what is untouched or waits

infix 4 _≋_ _≋ˢ_
_≋_ : State A → B.State A → Set
searching vs k ws   ≋ B.searching us h ys   = (vs ≡ us) × ((k ∼ h) × (ws ∼ʷ ys))
opening g vs ws i k ≋ B.opening e us ys j h = (g ≡ e) × ((vs ≡ us) × ((ws ∼ʷ ys) × ((i ∷ k) ∼ (j ∷ h))))
searching _ _ _     ≋ B.opening _ _ _ _ _   = ⊥
opening _ _ _ _ _   ≋ B.searching _ _ _     = ⊥

_≋ˢ_ : Search A → B.Search A → Set
s ≋ˢ r = (gap s ≡ B.gap r) × (now′ s ≋ B.now′ r)

lift-alike : (σ : C.State A) (ρ : Keep.State A) → σ Old.≈ ρ → lift σ ≋ B.lift ρ
lift-alike σ ρ (Old.alike e p w) = e , p , w

start-alike : (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (x : Tree A) → start n t x ≋ B.start n δ x
start-alike n t δ a x = lift-alike (C.start n t x) (Keep.start n δ x) (Old.start-alike n t δ a x)

root-alike : (n g : Nat) (x : Tree A) → opening-search n g x ≋ˢ BA.opening-search n g [] x
root-alike n g x = refl , start-alike n leaf [] nothing-decided x

------------------------------------------------------------------------
-- One microstep, in a round or between two

open-one-alike : (g : Nat) (vs : List A) (w : Waiting A) (u : L.Waiting A) (ws : List (Waiting A)) (us : List (L.Waiting A)) → (w ∷ ws) ∼ʷ (u ∷ us)
               → (k : List (Item A)) (h : List (F.Item A)) → k ∼ h → open-one g vs w ws k ≋ B.open-one g vs u us h
open-one-alike g vs (waits t i l r) (L.waits δ .i .l .r) ws us (a , refl , refl , refl , w) k h e =
  refl , refl , w , (refl , left-successor t δ a i , refl , refl , right-successor t δ a i , refl , e)

step-alike : (σ : State A) (ρ : B.State A) → σ ≋ ρ → step σ ≋ B.step ρ
step-alike (searching vs [] ws)               (B.searching .vs [] us)                   (refl , e , w) = refl , e , w
step-alike (searching vs (item n t x ∷ k) ws) (B.searching .vs (F.item .n δ .x ∷ h) us) (refl , (refl , a , refl , e) , w) =
  lift-alike (C.advance vs ws n t x k) (Keep.advance vs us n δ x h) (Old.advance-alike vs ws us w n t δ a x k h e)
step-alike (opening g vs (w ∷ ws) i k)        (B.opening .g .vs (u ∷ us) j h)           (refl , refl , c , e) = open-one-alike g vs w u ws us c (i ∷ k) (j ∷ h) e
step-alike (opening g vs [] i k)              (B.opening .g .vs [] j h)                 (refl , refl , c , e) = refl , e , tt
step-alike (searching _ [] _)       (B.searching _ (_ ∷ _) _)   (_ , () , _)
step-alike (searching _ (_ ∷ _) _)  (B.searching _ [] _)        (_ , () , _)
step-alike (opening _ _ [] _ _)     (B.opening _ _ (_ ∷ _) _ _) (_ , _ , () , _)
step-alike (opening _ _ (_ ∷ _) _ _) (B.opening _ _ [] _ _)     (_ , _ , () , _)

raise-alike : (g : Nat) (σ : State A) (ρ : B.State A) → σ ≋ ρ → raise g σ ≋ B.raise g ρ
raise-alike g (searching vs [] (w ∷ ws))  (B.searching .vs [] (u ∷ us))  (refl , e , c) = open-one-alike g vs w u ws us c [] [] tt
raise-alike g (searching _ [] [])         (B.searching _ [] [])          e = e
raise-alike g (searching _ (_ ∷ _) _)     (B.searching _ (_ ∷ _) _)      e = e
raise-alike g (opening _ _ _ _ _)         (B.opening _ _ _ _ _)          e = e
raise-alike g (searching _ [] [])         (B.searching _ [] (_ ∷ _))     (_ , _ , ())
raise-alike g (searching _ [] (_ ∷ _))    (B.searching _ [] [])          (_ , _ , ())
raise-alike g (searching _ [] _)          (B.searching _ (_ ∷ _) _)      (_ , () , _)
raise-alike g (searching _ (_ ∷ _) _)     (B.searching _ [] _)           (_ , () , _)

resume-alike : (q : Nat) (σ : State A) (ρ : B.State A) → σ ≋ ρ → resume q σ ≋ B.resume q ρ
resume-alike zero    σ ρ e = e
resume-alike (suc q) (searching _ [] _)        (B.searching _ [] _)        e = e
resume-alike (suc q) σ@(searching _ (_ ∷ _) _) ρ@(B.searching _ (_ ∷ _) _) e = resume-alike q (step σ) (B.step ρ) (step-alike σ ρ e)
resume-alike (suc q) σ@(opening _ _ _ _ _)     ρ@(B.opening _ _ _ _ _)     e = resume-alike q (step σ) (B.step ρ) (step-alike σ ρ e)
resume-alike (suc q) (searching _ [] _)        (B.searching _ (_ ∷ _) _)   (_ , () , _)
resume-alike (suc q) (searching _ (_ ∷ _) _)   (B.searching _ [] _)        (_ , () , _)

------------------------------------------------------------------------
-- What is seen

phase-alike : (σ : State A) (ρ : B.State A) → σ ≋ ρ → phase σ ≡ B.phase ρ
phase-alike (searching _ [] ws)      (B.searching _ [] us)      (_ , _ , w) = cong over (Old.same-status ws us w)
phase-alike (searching _ (_ ∷ _) _)  (B.searching _ (_ ∷ _) _)  e = refl
phase-alike (opening _ _ _ _ _)      (B.opening _ _ _ _ _)      e = refl
phase-alike (searching _ [] _)       (B.searching _ (_ ∷ _) _)  (_ , () , _)
phase-alike (searching _ (_ ∷ _) _)  (B.searching _ [] _)       (_ , () , _)

latest-alike : (σ : State A) (ρ : B.State A) → σ ≋ ρ → latest σ ≡ B.latest ρ
latest-alike (searching _ _ _)     (B.searching _ _ _)     (e , _)     = e
latest-alike (opening _ _ _ _ _)   (B.opening _ _ _ _ _)   (_ , e , _) = e

without-alike : (σ : State A) (ρ : B.State A) → σ ≋ ρ → without σ ≋ B.without ρ
without-alike (searching _ _ _)     (B.searching _ _ _)     (_ , e)     = refl , e
without-alike (opening _ _ _ _ _)   (B.opening _ _ _ _ _)   (g , _ , e) = g , refl , e

------------------------------------------------------------------------
-- Requests

private
  tick-at : (grow : Nat → Nat) (g h : Nat) → g ≡ h → (σ : State A) (ρ : B.State A) → σ ≋ ρ → tick grow (search′ g σ) ≋ˢ B.tick grow (B.search′ h ρ)
  tick-at grow g h p σ@(searching _ [] (_ ∷ _)) ρ@(B.searching _ [] (_ ∷ _)) e = cong grow p , subst (λ j → raise g σ ≋ B.raise j ρ) p (raise-alike g σ ρ e)
  tick-at grow g h p σ@(searching _ [] [])      ρ@(B.searching _ [] [])      e = p , step-alike σ ρ e
  tick-at grow g h p σ@(searching _ (_ ∷ _) _)  ρ@(B.searching _ (_ ∷ _) _)  e = p , step-alike σ ρ e
  tick-at grow g h p σ@(opening _ _ _ _ _)      ρ@(B.opening _ _ _ _ _)      e = p , step-alike σ ρ e
  tick-at grow g h p (searching _ [] [])        (B.searching _ [] (_ ∷ _))   (_ , _ , ())
  tick-at grow g h p (searching _ [] (_ ∷ _))   (B.searching _ [] [])        (_ , _ , ())
  tick-at grow g h p (searching _ [] _)         (B.searching _ (_ ∷ _) _)    (_ , () , _)
  tick-at grow g h p (searching _ (_ ∷ _) _)    (B.searching _ [] _)         (_ , () , _)
  tick-at grow g h p (searching _ _ _)          (B.opening _ _ _ _ _)        ()
  tick-at grow g h p (opening _ _ _ _ _)        (B.searching _ _ _)          ()

tick-alike : (grow : Nat → Nat) (s : Search A) (r : B.Search A) → s ≋ˢ r → tick grow s ≋ˢ B.tick grow r
tick-alike grow (search′ g σ) (B.search′ h ρ) (p , e) = tick-at grow g h p σ ρ e

ask-alike : (grow : Nat → Nat) (k q : Nat) (s : Search A) (r : B.Search A) → s ≋ˢ r → ask grow k q s ≋ˢ B.ask grow k q r
ask-alike grow zero    q       s r e = e
ask-alike grow (suc k) zero    s r e = e
ask-alike grow (suc k) (suc q) (search′ _ (searching _ [] []))        (B.search′ _ (B.searching _ [] []))        e = e
ask-alike grow (suc k) (suc q) s@(search′ _ (searching _ [] (_ ∷ _))) r@(B.search′ _ (B.searching _ [] (_ ∷ _))) e = ask-alike grow (suc k) q _ _ (tick-alike grow s r e)
ask-alike grow (suc k) (suc q) s@(search′ _ (searching _ (item _ _ x ∷ _) _)) r@(B.search′ _ (B.searching _ (F.item _ _ .x ∷ _) _)) e@(_ , _ , (_ , _ , refl , _) , _) =
  ask-alike grow (Keep.still x k) q _ _ (tick-alike grow s r e)
ask-alike grow (suc k) (suc q) s@(search′ _ (opening _ _ _ _ _))      r@(B.search′ _ (B.opening _ _ _ _ _))      e = ask-alike grow (suc k) q _ _ (tick-alike grow s r e)
ask-alike grow (suc k) (suc q) (search′ _ (searching _ [] []))        (B.search′ _ (B.searching _ [] (_ ∷ _)))   (_ , _ , _ , ())
ask-alike grow (suc k) (suc q) (search′ _ (searching _ [] (_ ∷ _)))   (B.search′ _ (B.searching _ [] []))        (_ , _ , _ , ())
ask-alike grow (suc k) (suc q) (search′ _ (searching _ [] _))         (B.search′ _ (B.searching _ (_ ∷ _) _))    (_ , _ , () , _)
ask-alike grow (suc k) (suc q) (search′ _ (searching _ (_ ∷ _) _))    (B.search′ _ (B.searching _ [] _))         (_ , _ , () , _)
ask-alike grow (suc k) (suc q) (search′ _ (searching _ _ _))          (B.search′ _ (B.opening _ _ _ _ _))        (_ , ())
ask-alike grow (suc k) (suc q) (search′ _ (opening _ _ _ _ _))        (B.search′ _ (B.searching _ _ _))          (_ , ())

-- The two services. Both count microsteps and both show CA17B's phases.
tries lists : (Nat → Nat) → (A : Set) → Service A
tries grow A = record { S = Search A ; asked = ask grow ; held = λ s → latest (now′ s) ; seen = λ s → phase (now′ s) ; taken = without′ }
lists grow A = record { S = B.Search A ; asked = B.ask grow ; held = λ s → B.latest (B.now′ s) ; seen = λ s → B.phase (B.now′ s) ; taken = BA.without′ }

replies : (Nat → Nat) → List (Nat × Nat) → Search A → List (Reply A) × Search A
replies grow = Client.replies (tries grow _)

repliesᴸ : (Nat → Nat) → List (Nat × Nat) → B.Search A → List (Reply A) × B.Search A
repliesᴸ grow = Client.replies (lists grow _)

services-alike : (grow : Nat → Nat) → Alike (tries grow A) (lists grow A) _≋ˢ_
services-alike grow = record
  { asked-alike = ask-alike grow
  ; held-alike  = λ s r e → latest-alike (now′ s) (B.now′ r) (snd e)
  ; seen-alike  = λ s r e → phase-alike (now′ s) (B.now′ r) (snd e)
  ; taken-alike = λ s r e → fst e , without-alike (now′ s) (B.now′ r) (snd e)
  }

-- Reply for reply, with its phase, and what is left corresponds.
same-replies : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A) (r : B.Search A) → s ≋ˢ r
             → (fst (replies grow qs s) ≡ fst (repliesᴸ grow qs r)) × (snd (replies grow qs s) ≋ˢ snd (repliesᴸ grow qs r))
same-replies grow = together (tries grow _) (lists grow _) (services-alike grow)

from-root : (grow : Nat → Nat) (n g : Nat) (x : Tree A) (qs : List (Nat × Nat))
          → fst (replies grow qs (opening-search n g x)) ≡ fst (repliesᴸ grow qs (BA.opening-search n g [] x))
from-root grow n g x qs = fst (same-replies grow qs (opening-search n g x) (BA.opening-search n g [] x) (root-alike n g x))
