{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, the theorem: the search with compressed stores and CA14G's with lists are
-- at the same place after every operation. Their answers are equal. What is pending and
-- what waits correspond one by one, in order: the same residual price, the same key and
-- subtrees, and stores that agree on EVERY key. No premise on trees, keys or stores.
module CA17D.Same where

open import Kics.Base
open import Kics.Bag using (subst; trans; cong)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11C.Agreement using (_≃_; left-successor; right-successor) renaming (start to nothing-decided)
open import CA11F.Machine as F using (onto; length)
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine as L using (module Keep)
open import CA14G.Rounds using (Empty)
import CA14G.Demand as D
open import CA17D.Machine

private variable
  A : Set

------------------------------------------------------------------------
-- The relation. `_∼_` is CA13B's, for pending items: price, lookups, subtree.

infix 4 _∼ʷ_ _≈_ _≈ˢ_
_∼ʷ_ : List (Waiting A) → List (L.Waiting A) → Set
[]                 ∼ʷ []                          = ⊤
(waits t i l r ∷ ws) ∼ʷ (L.waits δ j l′ r′ ∷ us) = (t ≃ δ) × (i ≡ j) × (l ≡ l′) × (r ≡ r′) × (ws ∼ʷ us)
[]                 ∼ʷ (_ ∷ _)                     = ⊥
(_ ∷ _)            ∼ʷ []                          = ⊥

record _≈_ (σ : State A) (ρ : Keep.State A) : Set where
  constructor alike
  field
    answers≡ : latest σ ≡ Keep.latest ρ
    pending∼ : now σ ∼ Keep.now ρ
    waiting∼ : later σ ∼ʷ Keep.later ρ
open _≈_ public

record _≈ˢ_ (s : Search A) (r : Keep.Search A) : Set where
  constructor alikeˢ
  field
    gap≡ : gap s ≡ Keep.gap r
    now≈ : now′ s ≈ Keep.now′ r
open _≈ˢ_ public

start-alike : (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (x : Tree A) → start n t x ≈ Keep.start n δ x
start-alike n t δ a x = alike refl (refl , a , refl , tt) tt

opening-alike : (n g : Nat) (x : Tree A) → opening n g x ≈ˢ D.opening n g [] x
opening-alike n g x = alikeˢ refl (start-alike n leaf [] (nothing-decided) x)

------------------------------------------------------------------------
-- One transition. The three cases of a choice: decided, put off, opened

advance-alike  : (vs : List A) (ws : List (Waiting A)) (us : List (L.Waiting A)) → ws ∼ʷ us → (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (x : Tree A)
               → (k : List (Item A)) (h : List (F.Item A)) → k ∼ h → advance vs ws n t x k ≈ Keep.advance vs us n δ x h
advanceC-alike : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (us : List (L.Waiting A)) → ws ∼ʷ us → (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) (l r : Tree A)
               → (k : List (Item A)) (h : List (F.Item A)) → k ∼ h → advanceC d vs ws n t i l r k ≈ Keep.advanceC d vs us n δ i l r h
advance-alike vs ws us w n t δ a (ret v)        k h e = alike refl e w
advance-alike vs ws us w n t δ a (choice i l r) k h e =
  subst (λ d → advanceC (at t i) vs ws n t i l r k ≈ Keep.advanceC d vs us n δ i l r h) (a i) (advanceC-alike (at t i) vs ws us w n t δ a i l r k h e)
advance-alike vs ws us w n t δ a fail           k h e = alike refl e w
advanceC-alike (just false) vs ws us w n       t δ a i l r k h e = alike refl (refl , a , refl , e) w
advanceC-alike (just true)  vs ws us w n       t δ a i l r k h e = alike refl (refl , a , refl , e) w
advanceC-alike nothing      vs ws us w zero    t δ a i l r k h e = alike refl e (a , refl , refl , refl , w)
advanceC-alike nothing      vs ws us w (suc n) t δ a i l r k h e =
  alike refl (refl , left-successor t δ a i , refl , refl , right-successor t δ a i , refl , e) w

resume-alike : (q : Nat) (σ : State A) (ρ : Keep.State A) → σ ≈ ρ → resume q σ ≈ Keep.resume q ρ
resume-alike zero    σ                              ρ                                          e = e
resume-alike (suc q) (state vs [] ws)               (Keep.state .vs [] us)                     (alike refl e w) = alike refl tt w
resume-alike (suc q) (state vs (item n t x ∷ k) ws) (Keep.state .vs (F.item .n δ .x ∷ h) us) (alike refl (refl , a , refl , e) w) =
  resume-alike q (advance vs ws n t x k) (Keep.advance vs us n δ x h) (advance-alike vs ws us w n t δ a x k h e)
resume-alike (suc q) (state _ [] _)      (Keep.state _ (_ ∷ _) _) (alike _ () _)
resume-alike (suc q) (state _ (_ ∷ _) _) (Keep.state _ [] _)      (alike _ () _)

------------------------------------------------------------------------
-- A new round. Both sides of each waiting choice get their own store

opened-alike : (g : Nat) (ws : List (Waiting A)) (us : List (L.Waiting A)) → ws ∼ʷ us → (k : List (Item A)) (h : List (F.Item A)) → k ∼ h
             → opened g ws k ∼ Keep.opened g us h
opened-alike g []                   []                        w                          k h e = e
opened-alike g (waits t i l r ∷ ws) (L.waits δ .i .l .r ∷ us) (a , refl , refl , refl , w) k h e =
  opened-alike g ws us w _ _ (refl , left-successor t δ a i , refl , refl , right-successor t δ a i , refl , e)

raise-alike : (g : Nat) (σ : State A) (ρ : Keep.State A) → σ ≈ ρ → raise g σ ≈ Keep.raise g ρ
raise-alike g (state vs [] ws)       (Keep.state .vs [] us)      (alike refl e w) = alike refl (opened-alike g ws us w [] [] tt) tt
raise-alike g (state _ (_ ∷ _) _)    (Keep.state _ (_ ∷ _) _)    e                = e
raise-alike g (state _ [] _)         (Keep.state _ (_ ∷ _) _)    (alike _ () _)
raise-alike g (state _ (_ ∷ _) _)    (Keep.state _ [] _)         (alike _ () _)

tick-alike : (grow : Nat → Nat) (s : Search A) (r : Keep.Search A) → s ≈ˢ r → tick grow s ≈ˢ Keep.tick grow r
tick-alike grow (search′ g (state vs [] []))               (Keep.search′ .g (Keep.state _ [] []))         (alikeˢ refl e)                = alikeˢ refl e
tick-alike grow (search′ g (state vs [] ws@(_ ∷ _)))       (Keep.search′ .g (Keep.state .vs [] us@(_ ∷ _))) (alikeˢ refl (alike refl e w)) =
  alikeˢ refl (alike refl (opened-alike g ws us w [] [] tt) tt)
tick-alike grow (search′ g (state vs (item n t x ∷ k) ws)) (Keep.search′ .g (Keep.state .vs (F.item .n δ .x ∷ h) us)) (alikeˢ refl (alike refl (refl , a , refl , e) w)) =
  alikeˢ refl (advance-alike vs ws us w n t δ a x k h e)
tick-alike grow (search′ _ (state _ [] _))       (Keep.search′ _ (Keep.state _ (_ ∷ _) _)) (alikeˢ _ (alike _ () _))
tick-alike grow (search′ _ (state _ (_ ∷ _) _))  (Keep.search′ _ (Keep.state _ [] _))      (alikeˢ _ (alike _ () _))
tick-alike grow (search′ _ (state _ [] []))      (Keep.search′ _ (Keep.state _ [] (_ ∷ _))) (alikeˢ _ (alike _ _ ()))
tick-alike grow (search′ _ (state _ [] (_ ∷ _))) (Keep.search′ _ (Keep.state _ [] []))      (alikeˢ _ (alike _ _ ()))

------------------------------------------------------------------------
-- Requests: any number of answers, any quota, zero included

ask-alike : (grow : Nat → Nat) (k q : Nat) (s : Search A) (r : Keep.Search A) → s ≈ˢ r → ask grow k q s ≈ˢ Keep.ask grow k q r
ask-alike grow zero    q       s r e = e
ask-alike grow (suc k) zero    s r e = e
ask-alike grow (suc k) (suc q) (search′ g (state vs [] []))               (Keep.search′ _ (Keep.state _ [] []))             e = e
ask-alike grow (suc k) (suc q) s@(search′ g (state vs [] (_ ∷ _)))        r@(Keep.search′ _ (Keep.state _ [] (_ ∷ _)))      e =
  ask-alike grow (suc k) q _ _ (tick-alike grow s r e)
ask-alike grow (suc k) (suc q) (search′ g (state vs (item n t x ∷ p) ws)) (Keep.search′ .g (Keep.state .vs (F.item .n δ .x ∷ h) us)) (alikeˢ refl (alike refl (refl , a , refl , e) w)) =
  ask-alike grow (Keep.still x k) q _ _ (alikeˢ refl (advance-alike vs ws us w n t δ a x p h e))
ask-alike grow (suc k) (suc q) (search′ _ (state _ [] _))       (Keep.search′ _ (Keep.state _ (_ ∷ _) _)) (alikeˢ _ (alike _ () _))
ask-alike grow (suc k) (suc q) (search′ _ (state _ (_ ∷ _) _))  (Keep.search′ _ (Keep.state _ [] _))      (alikeˢ _ (alike _ () _))
ask-alike grow (suc k) (suc q) (search′ _ (state _ [] []))      (Keep.search′ _ (Keep.state _ [] (_ ∷ _))) (alikeˢ _ (alike _ _ ()))
ask-alike grow (suc k) (suc q) (search′ _ (state _ [] (_ ∷ _))) (Keep.search′ _ (Keep.state _ [] []))      (alikeˢ _ (alike _ _ ()))

collect-alike : (σ : State A) (ρ : Keep.State A) → σ ≈ ρ → (fst (collect σ) ≡ fst (Keep.collect ρ)) × (snd (collect σ) ≈ snd (Keep.collect ρ))
collect-alike (state vs k ws) (Keep.state .vs h us) (alike refl e w) = refl , alike refl e w

-- Chunk for chunk the same, and what is left is alike.
same-chunks : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A) (r : Keep.Search A) → s ≈ˢ r
            → (fst (requests grow qs s) ≡ fst (D.requests grow qs r)) × (snd (requests grow qs s) ≈ˢ snd (D.requests grow qs r))
same-chunks grow []             s r e = refl , e
same-chunks grow ((k , q) ∷ qs) s r e with ask-alike grow k q s r e
... | alikeˢ g≡ e′ with collect-alike (now′ (ask grow k q s)) (Keep.now′ (Keep.ask grow k q r)) e′
...   | vs≡ , e″ with same-chunks grow qs (search′ _ _) (Keep.search′ _ _) (alikeˢ g≡ e″)
...     | more , last = (vs≡ ∷≡ more) , last
  where
  _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  refl ∷≡ refl = refl

------------------------------------------------------------------------
-- What a client sees of a state besides its answers

same-pending : (k : List (Item A)) (h : List (F.Item A)) → k ∼ h → length k ≡ length h
same-pending []      []      e               = refl
same-pending (_ ∷ k) (_ ∷ h) (_ , _ , _ , e) = cong suc (same-pending k h e)

same-waiting : (ws : List (Waiting A)) (us : List (L.Waiting A)) → ws ∼ʷ us → length ws ≡ length us
same-waiting []       []       w                   = refl
same-waiting (_ ∷ ws) (_ ∷ us) (_ , _ , _ , _ , w) = cong suc (same-waiting ws us w)

same-status : (ws : List (Waiting A)) (us : List (L.Waiting A)) → ws ∼ʷ us → finished ws ≡ Keep.finished us
same-status []      []      w = refl
same-status (_ ∷ _) (_ ∷ _) w = refl

Done : State A → Set
Done σ = Empty (now σ) × Empty (later σ)

same-end : (σ : State A) (ρ : Keep.State A) → σ ≈ ρ → Done σ → D.Done ρ
same-end (state _ [] [])      (Keep.state _ [] [])      e              d        = tt , tt
same-end (state _ [] [])      (Keep.state _ (_ ∷ _) _)  (alike _ () _) d
same-end (state _ [] [])      (Keep.state _ [] (_ ∷ _)) (alike _ _ ()) d
same-end (state _ (_ ∷ _) _)  ρ                         e              (() , _)
same-end (state _ [] (_ ∷ _)) ρ                         e              (_ , ())
