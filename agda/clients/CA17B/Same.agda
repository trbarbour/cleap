{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17B: a raise in small transitions is CA14G's raise. `closed` finishes in thought
-- what is half open. Each transition of the opening leaves `closed` as it is, and each
-- other one is CA14G's. So a pause anywhere, also with the answers taken out there, ends
-- in the same round.
module CA17B.Same where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (Item; item; onto; length)
open import CA11F.Meaning using (++-assoc; ++-[]; onto-++; onto-[])
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Bands using (sides; sides-++)
open import CA14G.Rounds using (Empty)
open import CA17B.Machine

private variable
  A : Set

closed : State A → Keep.State A
closed (searching vs k ws)   = Keep.state vs k ws
closed (opening g vs ws i k) = Keep.state vs (Keep.opened g ws (i ∷ k)) []

------------------------------------------------------------------------
-- One transition

Preparing : State A → Set
Preparing (searching _ _ _)   = ⊥
Preparing (opening _ _ _ _ _) = ⊤

-- What it touches. These hold by computation for lists `ws` and `k` of which nothing is
-- known, and nothing on the right waits for them. So a transition doesn't look into them,
-- and leaves no work to a later one that depends on their length.
one-choice : (g : Nat) (vs : List A) (δ : Decisions) (i : ID) (l r : Tree A) (ws : List (Waiting A)) (j : Item A) (k : List (Item A))
           → step (opening g vs (waits δ i l r ∷ ws) j k) ≡ opening g vs ws (item g ((i , false) ∷ δ) l) (item g ((i , true) ∷ δ) r ∷ j ∷ k)
one-choice g vs δ i l r ws j k = refl

first-choice : (g : Nat) (vs : List A) (δ : Decisions) (i : ID) (l r : Tree A) (ws : List (Waiting A))
             → raise g (searching vs [] (waits δ i l r ∷ ws)) ≡ opening g vs ws (item g ((i , false) ∷ δ) l) (item g ((i , true) ∷ δ) r ∷ [])
first-choice g vs δ i l r ws = refl

no-choice : (g : Nat) (vs : List A) (i : Item A) (k : List (Item A)) → step (opening g vs [] i k) ≡ searching vs (i ∷ k) []
no-choice g vs i k = refl

-- No answer comes from an item before all are in their places.
quiet : (σ : State A) → Preparing σ → latest (step σ) ≡ latest σ
quiet (opening g vs (waits _ _ _ _ ∷ ws) i k) p = refl
quiet (opening g vs []                   i k) p = refl

step-closed : (σ : State A) → Preparing σ → closed (step σ) ≡ closed σ
step-closed (opening g vs (waits _ _ _ _ ∷ ws) i k) p = refl
step-closed (opening g vs []                   i k) p = refl

raise-closed : (g : Nat) (σ : State A) → closed (raise g σ) ≡ Keep.raise g (closed σ)
raise-closed g (searching vs [] [])                   = refl
raise-closed g (searching vs [] (waits _ _ _ _ ∷ ws)) = refl
raise-closed g (searching vs (_ ∷ _) ws)              = refl
raise-closed g (opening g′ vs ws i k)                 = sym (busy ws i k)
  where
  busy : (ws : List (Waiting _)) (i : Item _) (k : List (Item _)) → Keep.raise g (Keep.state vs (Keep.opened g′ ws (i ∷ k)) []) ≡ Keep.state vs (Keep.opened g′ ws (i ∷ k)) []
  busy []                   i k = refl
  busy (waits δ j l r ∷ ws) i k = busy ws (item g′ ((j , false) ∷ δ) l) (item g′ ((j , true) ∷ δ) r ∷ i ∷ k)

------------------------------------------------------------------------
-- The invariant of a raise of `ws`. In storage order, what is done is the first part of
-- `ws`. In the order of the tree it is the last part, and its sides are ready.

record Partly (g : Nat) (ws rest : List (Waiting A)) (k : List (Item A)) : Set where
  constructor partly
  field
    done   : List (Waiting A)
    parts  : ws ≡ done ++ rest
    placed : k ≡ sides g (onto done [])
open Partly public

Midway : Nat → List A → List (Waiting A) → State A → Set
Midway g vs ws (opening g′ vs′ rest i k) = (g′ ≡ g) × ((vs′ ≡ vs) × Partly g ws rest (i ∷ k))
Midway g vs ws (searching vs′ k rest)    = (vs′ ≡ vs) × ((rest ≡ []) × (k ≡ sides g (onto ws [])))

private
  last-sides : (g : Nat) (done : List (Waiting A)) (δ : Decisions) (j : ID) (l r : Tree A)
             → item g ((j , false) ∷ δ) l ∷ item g ((j , true) ∷ δ) r ∷ sides g (onto done []) ≡ sides g (onto (done ++ (waits δ j l r ∷ [])) [])
  last-sides g done δ j l r = sym (cong (sides g) (turned done []))
    where
    turned : (us vs : List (Waiting _)) → onto (us ++ (waits δ j l r ∷ [])) vs ≡ waits δ j l r ∷ onto us vs
    turned []       vs = refl
    turned (u ∷ us) vs = turned us (u ∷ vs)

begins : (g : Nat) (vs : List A) (w : Waiting A) (ws : List (Waiting A)) → Midway g vs (w ∷ ws) (raise g (searching vs [] (w ∷ ws)))
begins g vs (waits δ j l r) ws = refl , refl , partly (waits δ j l r ∷ []) refl refl

goes-on : (g : Nat) (vs : List A) (ws : List (Waiting A)) (σ : State A) → Preparing σ → Midway g vs ws σ → Midway g vs ws (step σ)
goes-on g vs ws (opening g vs (waits δ j l r ∷ rest) i k) p (refl , refl , partly done e f) =
  refl , refl , partly (done ++ (waits δ j l r ∷ [])) (trans e (sym (++-assoc done _ rest)))
    (trans (cong (λ k → item g _ l ∷ item g _ r ∷ k) f) (last-sides g done δ j l r))
goes-on g vs ws (opening g vs [] i k) p (refl , refl , partly done e f) =
  refl , refl , trans f (cong (λ us → sides g (onto us [])) (sym (trans e (++-[] done))))

-- What is untouched and what is ready are together the whole new round.
whole : (g : Nat) (ws rest : List (Waiting A)) (k : List (Item A)) → Partly g ws rest k → sides g (onto rest []) ++ k ≡ sides g (onto ws [])
whole g ws rest k (partly done e f) = trans (cong (sides g (onto rest []) ++_) f)
  (trans (sym (sides-++ g (onto rest []) (onto done []))) (cong (sides g) (trans (joined done rest) (cong (λ us → onto us []) (sym e)))))
  where
  joined : (us vs : List (Waiting _)) → onto vs [] ++ onto us [] ≡ onto (us ++ vs) []
  joined us vs = trans (onto-[] vs (onto us [])) (sym (twice us vs []))
    where
    twice : (us vs ys : List (Waiting _)) → onto (us ++ vs) ys ≡ onto vs (onto us ys)
    twice []       vs ys = refl
    twice (u ∷ us) vs ys = twice us vs (u ∷ ys)

------------------------------------------------------------------------
-- Any number of transitions. The exchange rate: the transitions that a half-open raise
-- still needs come first, and each one after them is one of CA14G's.

to-open : State A → Nat
to-open (searching _ _ _)    = zero
to-open (opening _ _ ws _ _) = suc (length ws)

resume-closed : (q : Nat) (σ : State A) → closed (resume q σ) ≡ Keep.resume (q - to-open σ) (closed σ)
resume-closed zero    (searching vs k ws)                    = refl
resume-closed zero    (opening g vs ws i k)                  = refl
resume-closed (suc q) (searching vs [] ws)                   = refl
resume-closed (suc q) (searching vs (item n δ t ∷ k) ws)     = resume-closed q (lift (Keep.advance vs ws n δ t k))
resume-closed (suc q) (opening g vs (waits δ j l r ∷ ws) i k) = resume-closed q (opening g vs ws (item g ((j , false) ∷ δ) l) (item g ((j , true) ∷ δ) r ∷ i ∷ k))
resume-closed (suc q) (opening g vs [] i k)                  = resume-closed q (searching vs (i ∷ k) [])

-- A pause costs nothing and changes nothing.
pause : (p q : Nat) (σ : State A) → resume q (resume p σ) ≡ resume (p + q) σ
pause zero    q       σ                          = refl
pause (suc p) zero    (searching vs [] ws)       = refl
pause (suc p) (suc q) (searching vs [] ws)       = refl
pause (suc p) q       σ@(searching _ (_ ∷ _) _)  = pause p q (step σ)
pause (suc p) q       σ@(opening _ _ _ _ _)      = pause p q (step σ)

private
  within : (r : Nat) (σ : Keep.State A) → resume r (lift σ) ≡ lift (Keep.resume r σ)
  within zero    σ                                   = refl
  within (suc r) (Keep.state vs [] ws)               = refl
  within (suc r) (Keep.state vs (item n δ t ∷ k) ws) = within r (Keep.advance vs ws n δ t k)

  opens : (g : Nat) (vs : List A) (ws : List (Waiting A)) (i : Item A) (k : List (Item A)) (r : Nat)
        → resume (suc (length ws) + r) (opening g vs ws i k) ≡ resume r (searching vs (Keep.opened g ws (i ∷ k)) [])
  opens g vs []                   i k r = refl
  opens g vs (waits δ j l r ∷ ws) i k q = opens g vs ws (item g ((j , false) ∷ δ) l) (item g ((j , true) ∷ δ) r ∷ i ∷ k) q

-- If m choices wait, the raise and m transitions are the old raise, to the same state.
-- The m are the m - 1 other choices and the one that ends the opening.
raised : (g r : Nat) (σ : Keep.State A) → Empty (Keep.now σ) → resume (length (Keep.later σ) + r) (raise g (lift σ)) ≡ lift (Keep.resume r (Keep.raise g σ))
raised g r (Keep.state vs [] [])                     d = within r (Keep.state vs [] [])
raised g r (Keep.state vs [] (waits δ i l r′ ∷ ws)) d = trans (opens g vs ws _ _ r) (within r (Keep.state vs (Keep.opened g ws _) []))

-- And with a pause after any number of transitions.
interrupted : (g p q r : Nat) (σ : Keep.State A) → Empty (Keep.now σ) → p + q ≡ length (Keep.later σ) + r
            → resume q (resume p (raise g (lift σ))) ≡ lift (Keep.resume r (Keep.raise g σ))
interrupted g p q r σ d e = trans (pause p q (raise g (lift σ))) (trans (cong (λ n → resume n (raise g (lift σ))) e) (raised g r σ d))

------------------------------------------------------------------------
-- The answers may be taken out at the pause

under : List A → State A → State A
under us (searching vs k ws)   = searching (vs ++ us) k ws
under us (opening g vs ws i k) = opening g (vs ++ us) ws i k

private
  advance-under  : (us vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                 → lift (Keep.advance (vs ++ us) ws n δ t k) ≡ under us (lift (Keep.advance vs ws n δ t k))
  advanceC-under : (d : Maybe Bool) (us vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                 → lift (Keep.advanceC d (vs ++ us) ws n δ i l r k) ≡ under us (lift (Keep.advanceC d vs ws n δ i l r k))
  advance-under us vs ws n δ (ret _)        k = refl
  advance-under us vs ws n δ (choice i l r) k = advanceC-under (decided i δ) us vs ws n δ i l r k
  advance-under us vs ws n δ fail           k = refl
  advanceC-under (just false) us vs ws n       δ i l r k = refl
  advanceC-under (just true)  us vs ws n       δ i l r k = refl
  advanceC-under nothing      us vs ws zero    δ i l r k = refl
  advanceC-under nothing      us vs ws (suc n) δ i l r k = refl

resume-under : (us : List A) (q : Nat) (σ : State A) → resume q (under us σ) ≡ under us (resume q σ)
resume-under us zero    σ                                       = refl
resume-under us (suc q) (searching vs [] ws)                    = refl
resume-under us (suc q) (searching vs (item n δ t ∷ k) ws)      = trans (cong (resume q) (advance-under us vs ws n δ t k)) (resume-under us q _)
resume-under us (suc q) (opening g vs (waits δ j l r ∷ ws) i k) = resume-under us q (opening g vs ws _ _)
resume-under us (suc q) (opening g vs [] i k)                   = resume-under us q (searching vs (i ∷ k) [])

private
  back : (σ : State A) → under (latest σ) (without σ) ≡ σ
  back (searching vs k ws)   = refl
  back (opening g vs ws i k) = refl

  latest-under : (us : List A) (σ : State A) → latest (under us σ) ≡ latest σ ++ us
  latest-under us (searching vs k ws)   = refl
  latest-under us (opening g vs ws i k) = refl

  without-under : (us : List A) (σ : State A) → without (under us σ) ≡ without σ
  without-under us (searching vs k ws)   = refl
  without-under us (opening g vs ws i k) = refl

  later-first : (vs us : List A) → onto (vs ++ us) [] ≡ onto us [] ++ onto vs []
  later-first vs us = trans (go vs []) (sym (onto-[] us (onto vs [])))
    where
    go : (vs ys : List _) → onto (vs ++ us) ys ≡ onto us (onto vs ys)
    go []       ys = refl
    go (v ∷ vs) ys = go vs (v ∷ ys)

  goes-under : (q : Nat) (σ : State A) → under (latest σ) (resume q (without σ)) ≡ resume q σ
  goes-under q σ = trans (sym (resume-under (latest σ) q (without σ))) (cong (resume q) (back σ))

-- The two chunks are together the one without the collection, and the same work is left.
taken : (q : Nat) (σ : State A) → fst (collect σ) ++ fst (collect (resume q (snd (collect σ)))) ≡ fst (collect (resume q σ))
taken q σ = trans (sym (later-first (latest ρ) (latest σ))) (cong (λ vs → onto vs []) (trans (sym (latest-under (latest σ) ρ)) (cong latest (goes-under q σ))))
  where ρ = resume q (without σ)

same-rest : (q : Nat) (σ : State A) → snd (collect (resume q (snd (collect σ)))) ≡ snd (collect (resume q σ))
same-rest q σ = trans (sym (without-under (latest σ) (resume q (without σ)))) (cong without (goes-under q σ))
