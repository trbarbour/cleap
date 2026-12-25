{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, what the stores hold, counted item by item: after any transitions at most
-- two nodes for each decision that the list version has there, in what is pending and in
-- what waits. A cell that items share is counted for each of them, so this says nothing
-- about the ratio of live memory: lists share almost everything where tries copy
-- (CA17D.Controls.copied has the counts for one such tree).
module CA17D.Size where

open import Kics.Base
open import Kics.Bag using (trans; subst; sym)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11C.Agreement using (_≃_)
open import CA11C.Size using (nodes; put-nodes; +-mono)
open import CA11F.Machine as F using (length)
open import CA13B.Kept using (twice; twice-+; store-nodes; bindings; Small; all-small)
open import CA14G.Machine as L using (module Keep)
import CA14G.Demand as D
open import CA17D.Machine
open import CA17D.Same
open import CA17D.Client using (ticks; ticks-alike)

private variable
  A : Set

waiting-nodes : List (Waiting A) → Nat
waiting-nodes []                   = 0
waiting-nodes (waits t _ _ _ ∷ ws) = nodes t + waiting-nodes ws

waiting-bindings : List (L.Waiting A) → Nat
waiting-bindings []                     = 0
waiting-bindings (L.waits δ _ _ _ ∷ us) = length δ + waiting-bindings us

Smallʷ : List (Waiting A) → List (L.Waiting A) → Set
Smallʷ []                   []                     = ⊤
Smallʷ (waits t _ _ _ ∷ ws) (L.waits δ _ _ _ ∷ us) = (nodes t ≤ twice (length δ)) × Smallʷ ws us
Smallʷ []                   (_ ∷ _)                = ⊥
Smallʷ (_ ∷ _)              []                     = ⊥

Smallˢ : State A → Keep.State A → Set
Smallˢ σ ρ = Small (now σ) (Keep.now ρ) × Smallʷ (later σ) (Keep.later ρ)

private
  one-more : (t : Trie Bool) (δ : Decisions) (i : ID) (b : Bool) → nodes t ≤ twice (length δ) → nodes (put i b t) ≤ twice (length ((i , b) ∷ δ))
  one-more t δ i b p = ≤-trans (nodes (put i b t)) (2 + nodes t) (twice (suc (length δ))) (put-nodes i b t) p

  advance-small  : (vs : List A) (ws : List (Waiting A)) (us : List (L.Waiting A)) → Smallʷ ws us → (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → nodes t ≤ twice (length δ) → (x : Tree A)
                 → (k : List (Item A)) (h : List (F.Item A)) → Small k h → Smallˢ (advance vs ws n t x k) (Keep.advance vs us n δ x h)
  advanceC-small : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (us : List (L.Waiting A)) → Smallʷ ws us → (n : Nat) (t : Trie Bool) (δ : Decisions) → nodes t ≤ twice (length δ) → (i : ID) (l r : Tree A)
                 → (k : List (Item A)) (h : List (F.Item A)) → Small k h → Smallˢ (advanceC d vs ws n t i l r k) (Keep.advanceC d vs us n δ i l r h)
  advance-small vs ws us w n t δ a p (ret v)        k h e = e , w
  advance-small vs ws us w n t δ a p (choice i l r) k h e =
    subst (λ d → Smallˢ (advanceC (at t i) vs ws n t i l r k) (Keep.advanceC d vs us n δ i l r h)) (a i) (advanceC-small (at t i) vs ws us w n t δ p i l r k h e)
  advance-small vs ws us w n t δ a p fail           k h e = e , w
  advanceC-small (just false) vs ws us w n       t δ p i l r k h e = (p , e) , w
  advanceC-small (just true)  vs ws us w n       t δ p i l r k h e = (p , e) , w
  advanceC-small nothing      vs ws us w zero    t δ p i l r k h e = e , p , w
  advanceC-small nothing      vs ws us w (suc n) t δ p i l r k h e = (one-more t δ i false p , one-more t δ i true p , e) , w

  opened-small : (g : Nat) (ws : List (Waiting A)) (us : List (L.Waiting A)) → ws ∼ʷ us → Smallʷ ws us → (k : List (Item A)) (h : List (F.Item A)) → Small k h
               → Small (opened g ws k) (Keep.opened g us h)
  opened-small g []                   []                        w                              s       k h e = e
  opened-small g (waits t i l r ∷ ws) (L.waits δ .i .l .r ∷ us) (a , refl , refl , refl , w) (p , s) k h e =
    opened-small g ws us w s _ _ (one-more t δ i false p , one-more t δ i true p , e)

tick-small : (grow : Nat → Nat) (s : Search A) (r : Keep.Search A) → s ≈ˢ r → Smallˢ (now′ s) (Keep.now′ r) → Smallˢ (now′ (tick grow s)) (Keep.now′ (Keep.tick grow r))
tick-small grow (search′ g (state vs [] []))               (Keep.search′ .g (Keep.state _ [] []))         (alikeˢ refl e)                m = m
tick-small grow (search′ g (state vs [] ws@(_ ∷ _)))       (Keep.search′ .g (Keep.state .vs [] us@(_ ∷ _))) (alikeˢ refl (alike refl e w)) (_ , m) =
  opened-small g ws us w m [] [] tt , tt
tick-small grow (search′ g (state vs (item n t x ∷ k) ws)) (Keep.search′ .g (Keep.state .vs (F.item .n δ .x ∷ h) us)) (alikeˢ refl (alike refl (refl , a , refl , e) w)) ((p , m) , m′) =
  advance-small vs ws us m′ n t δ a p x k h m
tick-small grow (search′ _ (state _ [] _))       (Keep.search′ _ (Keep.state _ (_ ∷ _) _)) (alikeˢ _ (alike _ () _)) m
tick-small grow (search′ _ (state _ (_ ∷ _) _))  (Keep.search′ _ (Keep.state _ [] _))      (alikeˢ _ (alike _ () _)) m
tick-small grow (search′ _ (state _ [] []))      (Keep.search′ _ (Keep.state _ [] (_ ∷ _))) (alikeˢ _ (alike _ _ ())) m
tick-small grow (search′ _ (state _ [] (_ ∷ _))) (Keep.search′ _ (Keep.state _ [] []))      (alikeˢ _ (alike _ _ ())) m

private
  ticks-small : (grow : Nat → Nat) (q : Nat) (s : Search A) (r : Keep.Search A) → s ≈ˢ r → Smallˢ (now′ s) (Keep.now′ r)
              → Smallˢ (now′ (ticks grow q s)) (Keep.now′ (D.ticks grow q r))
  ticks-small grow zero    s r e m = m
  ticks-small grow (suc q) s r e m = ticks-small grow q _ _ (tick-alike grow s r e) (tick-small grow s r e m)

  all-smallʷ : (ws : List (Waiting A)) (us : List (L.Waiting A)) → Smallʷ ws us → waiting-nodes ws ≤ twice (waiting-bindings us)
  all-smallʷ []                   []                     m       = tt
  all-smallʷ (waits t _ _ _ ∷ ws) (L.waits δ _ _ _ ∷ us) (p , m) =
    subst (nodes t + waiting-nodes ws ≤_) (twice-+ (length δ) (waiting-bindings us))
      (+-mono (nodes t) (twice (length δ)) (waiting-nodes ws) (twice (waiting-bindings us)) p (all-smallʷ ws us m))

-- After any number of transitions, through any number of rounds.
module _ (grow : Nat → Nat) (n g q : Nat) (x : Tree A) where

  private
    σ = now′ (ticks grow q (opening n g x))
    ρ = Keep.now′ (D.ticks grow q (D.opening n g [] x))
    m = ticks-small grow q _ _ (opening-alike n g x) ((tt , tt) , tt)

  kept≤ : store-nodes (now σ) + waiting-nodes (later σ) ≤ twice (bindings (Keep.now ρ) + waiting-bindings (Keep.later ρ))
  kept≤ = subst (store-nodes (now σ) + waiting-nodes (later σ) ≤_) (twice-+ (bindings (Keep.now ρ)) (waiting-bindings (Keep.later ρ)))
    (+-mono (store-nodes (now σ)) (twice (bindings (Keep.now ρ))) (waiting-nodes (later σ)) (twice (waiting-bindings (Keep.later ρ)))
      (all-small (now σ) (Keep.now ρ) (fst m)) (all-smallʷ (later σ) (Keep.later ρ) (snd m)))

  same-counts : (length (now σ) ≡ length (Keep.now ρ)) × (length (later σ) ≡ length (Keep.later ρ))
  same-counts = same-pending _ _ (pending∼ e) , same-waiting _ _ (waiting∼ e)
    where e = now≈ (ticks-alike grow q (opening n g x) (D.opening n g [] x) (opening-alike n g x))
