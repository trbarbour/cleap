{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29N, the kept answers are the ones that asking again would give, at every place, and so the
-- run is CA28M's, payment by payment and pair by pair. Its theorems follow. No statement has a premise.
module CA29N.KeptRight where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (known)
open import CA13I.Replay using (Trace ; trace ; traced ; on-answers)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; with-way)
open import CA23R.Routes using (over ; flat ; tracing ; from-caller ; going-on)
open import CA23R.Serve
open import CA24N.Reuse using (noted-down)
open import CA28M.Work
import CA28M.Client as Asking-again
open Asking-again using (Event ; gives ; spent ; results ; total ; Record ; if-known ; noted ; begun)
open import CA29N.Kept

private variable
  A B C : Set

------------------------------------------------------------------------
-- 1. Reading the answers instead of asking

noted-same : (ks : List ID) (own : Decisions) → noted-by own (ask-all ks own) ≡ noted ks own
noted-same ks []              = refl
noted-same ks ((i , b) ∷ own) = cong (noted-down (known i ks) i b) (noted-same ks own)

begun-same : (ks : List ID) (own : Decisions) (n : Nat) → begun-by own (ask-all ks own) n ≡ begun ks own n
begun-same ks []              n = refl
begun-same ks ((i , _) ∷ own) n = cong (if-known (known i ks) n) (begun-same ks own (suc n))

------------------------------------------------------------------------
-- 2. The state without the answers is CA28M's, and the answers are those of asking again.

module _ {B : Set} {own : Decisions} where

  without-answers : State B own → Asking-again.State B
  without-answers (untouched w)       = Asking-again.untouched w
  without-answers (one-served w)      = Asking-again.one-served w
  without-answers (ready v ks w cs r) = Asking-again.ready v ks w r
  without-answers used-up             = Asking-again.used-up

  Fresh : State B own → Set
  Fresh (ready v ks w cs r) = cs ≡ ask-all ks own
  Fresh _                   = ⊤

Same : {own : Decisions} → State B own → Asking-again.State B → Set
Same st old = (without-answers st ≡ old) × Fresh st

module _ {B : Set} {own : Decisions} where

  enter-same : (i : ID) (b : Bool) (st : State B own) → Fresh st → Same (enter i b st) (Asking-again.enter i (without-answers st))
  enter-same i b (untouched w)       f    = refl , tt
  enter-same i b (one-served w)      f    = refl , tt
  enter-same i b (ready v ks w cs r) refl = refl , refl
  enter-same i b used-up             f    = refl , tt

  scope-same : (st : State B own) → in-scope-of st ≡ Asking-again.in-scope-of (without-answers st)
  scope-same (untouched w)       = refl
  scope-same (one-served w)      = refl
  scope-same (ready v ks w cs r) = refl
  scope-same used-up             = refl

  leave-same : {i : ID} {b : Bool} (before : State B own) (st : State B ((i , b) ∷ own)) → Fresh st
             → Same (leave before st) (Asking-again.leave i (without-answers before) (without-answers st))
  leave-same         before (untouched w)              f    = refl , tt
  leave-same         before (one-served w)             f    = refl , tt
  leave-same {i = i} before (ready v ks w cs r) refl =
    cong (λ q → Asking-again.ready v ks w (if-known (known i ks) q r)) (scope-same before) , refl
  leave-same         before used-up                    f    = refl , tt

  -- Turning to the other side is coming back and going down again.
  turn-same : (i : ID) {b : Bool} (b′ : Bool) (before : Asking-again.State B) (st : State B ((i , b) ∷ own)) → Fresh st
            → Same (turn i b′ st) (Asking-again.enter i (Asking-again.leave i before (without-answers st)))
  turn-same i b′ before (untouched w)             f    = refl , tt
  turn-same i b′ before (one-served w)            f    = refl , tt
  turn-same i b′ before (ready v ks w cs r) refl = cong (Asking-again.ready v ks w) (by (known i ks)) , refl
    where
    by : (c : Bool) → if-known c nothing r ≡ if-known c nothing (if-known c (Asking-again.in-scope-of before) r)
    by true  = refl
    by false = refl
  turn-same i b′ before used-up                   f    = refl , tt

------------------------------------------------------------------------
-- 3. One run is the other.

module _ {A B C : Set} (go : Going A B C) (n₀ : Nat) (δ : Decisions) (u : Tree B) where
  open Engine go using (afresh ; listed)
  private
    module N = Keeping go
    module O = Asking-again.Budgeted go
    module New = N.Run n₀ δ u
    module Old = O.Run n₀ δ u

    -- What comes next is the same from states that are the same.
    Alike : (own : Decisions) → N.Next-at own → Asking-again.Next-with B C → Set
    Alike own next old = (p : Status) (st : State B own) → Fresh st → next p st ≡ old p (without-answers st)

    relay-same : (s : Stream C) (p : Status) (st : Asking-again.State B) (next : Status → Stream (Event C)) (old : Asking-again.Next-with B C)
               → ((q : Status) → next q ≡ old q st) → N.relay s p next ≡ O.relay s p st old
    relay-same (yield c s) p st next old e = cong (yield (gives c)) (relay-same s p st next old e)
    relay-same (done q)    p st next old e = e (both p q)

    module _ (own : Decisions) (next : N.Next-at own) (old : Asking-again.Next-with B C) (e : Alike own next old) where

      ordinary-same : (x : Trace A) (st : State B own) → Fresh st → (p : Status) → New.ordinarily own next x st p ≡ Old.ordinarily x (without-answers st) p old
      ordinary-same x st f p = relay-same (afresh δ u x exhausted done) p _ _ old (λ q → e q st f)

      bought-same : (v : Tree B) (ks : List ID) (w : Nat) (x : Trace A) (p : Status) (r : Paid (Record B))
                  → New.bought-record own next v ks w (ask-all ks own) x p r ≡ Old.bought-record v ks w x p old r
      bought-same v ks w x p (just (r , left)) = cong (yield (spent _ _)) (relay-same (listed δ r x exhausted done) p _ _ old (λ q → e q (ready v ks left (ask-all ks own) (just r)) refl))
      bought-same v ks w x p nothing           = cong (yield (spent _ _)) (ordinary-same x used-up tt p)

      make-same : (v : Tree B) (ks : List ID) (w : Nat) (a : A) (n : Nat) (p : Status)
                → New.make-record own next v ks w (ask-all ks own) (trace a own n) p ≡ Old.make-record v ks w (trace a own n) p old
      make-same v ks w a n p = trans
        (cong (λ m → New.bought-record own next v ks w (ask-all ks own) (trace a own n) p (gather-within with-way w m 0 [] (noted-by own (ask-all ks own) ++ δ) v)) (begun-same ks own n))
        (trans (cong (λ δ′ → New.bought-record own next v ks w (ask-all ks own) (trace a own n) p (gather-within with-way w (begun ks own n) 0 [] (δ′ ++ δ) v)) (noted-same ks own))
          (bought-same v ks w (trace a own n) p _))

      keys-same : (w : Nat) (a : A) (n : Nat) (p : Status) (r : Paid (Tree B × List ID)) → New.bought-keys own next w (trace a own n) p r ≡ Old.bought-keys w (trace a own n) p old r
      keys-same w a n p (just ((v , ks) , left)) = cong (yield (spent _ _)) (make-same v ks left a n p)
      keys-same w a n p nothing                  = cong (yield (spent _ _)) (ordinary-same (trace a own n) used-up tt p)

      serve-same : (a : A) (n : Nat) (p : Status) (st : State B own) → Fresh st → New.serve own next (trace a own n) p st ≡ Old.serve (trace a own n) p (without-answers st) old
      serve-same a n p (untouched w)              f    = ordinary-same (trace a own n) (one-served w) tt p
      serve-same a n p (one-served w)             f    = keys-same w a n p _
      serve-same a n p (ready v ks w cs nothing)  refl = make-same v ks w a n p
      serve-same a n p (ready v ks w cs (just r)) refl = relay-same (listed δ r (trace a own n) exhausted done) p _ _ old (λ q → e q (ready v ks w cs (just r)) refl)
      serve-same a n p used-up                    f    = ordinary-same (trace a own n) used-up tt p

    -- A step from a state that is only known to be the same
    step : {own : Decisions} {next : N.Next-at own} {old : Asking-again.Next-with B C} → Alike own next old
         → (p : Status) (st : State B own) (st′ : Asking-again.State B) → Same st st′ → next p st ≡ old p st′
    step e p st _ (refl , f) = e p st f

    tree-same  : (n : Nat) (own ε : Decisions) (t : Tree A) (next : N.Next-at own) (old : Asking-again.Next-with B C) → Alike own next old
               → Alike own (λ p st → New.along-tree n own ε t p st next) (λ p st → Old.along-tree n own ε t p st old)
    tree-sameC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (i : ID) (t t′ : Tree A) (next : N.Next-at own) (old : Asking-again.Next-with B C) → Alike own next old
               → Alike own (λ p st → New.along-treeC d n own ε i t t′ p st next) (λ p st → Old.along-treeC d n own ε i t t′ p st old)
    tree-same n own ε (ret a)         next old e p st f = serve-same own next old e a n p st f
    tree-same n own ε (choice i t t′) next old e p st f = tree-sameC (decided i ε) n own ε i t t′ next old e p st f
    tree-same n own ε fail            next old e p st f = e p st f
    tree-sameC (just false) n       own ε i t t′ next old e p st f = tree-same n own ε t next old e p st f
    tree-sameC (just true)  n       own ε i t t′ next old e p st f = tree-same n own ε t′ next old e p st f
    tree-sameC nothing      zero    own ε i t t′ next old e p st f = e cut st f
    tree-sameC nothing      (suc n) own ε i t t′ next old e p st f =
      step {next = λ p st → New.along-tree n ((i , false) ∷ own) ((i , false) ∷ ε) t p st after} {old = λ p st → Old.along-tree n ((i , false) ∷ own) ((i , false) ∷ ε) t p st after-old}
        (tree-same n ((i , false) ∷ own) ((i , false) ∷ ε) t after after-old second) p _ _ (enter-same i false st f)
      where
      last : State B ((i , false) ∷ own) → N.Next-at ((i , true) ∷ own)
      last s q′ s′ = next q′ (leave (leave st s) s′)
      last-old : Asking-again.State B → Asking-again.Next-with B C
      last-old s q′ s′ = old q′ (Asking-again.leave i (Asking-again.leave i (without-answers st) s) s′)
      after : N.Next-at ((i , false) ∷ own)
      after q s = New.along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q (turn i true s) (last s)
      after-old : Asking-again.Next-with B C
      after-old q s = Old.along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q (Asking-again.enter i (Asking-again.leave i (without-answers st) s)) (last-old s)
      third : (s : State B ((i , false) ∷ own)) → Fresh s → Alike ((i , true) ∷ own) (last s) (last-old (without-answers s))
      third s g q′ s′ g′ = step {next = next} {old = old} e q′ _ _ (both-back (leave-same st s g))
        where
        both-back : Same (leave st s) (Asking-again.leave i (without-answers st) (without-answers s))
                  → Same (leave (leave st s) s′) (Asking-again.leave i (Asking-again.leave i (without-answers st) (without-answers s)) (without-answers s′))
        both-back (h , _) = let h′ , f′ = leave-same (leave st s) s′ g′ in trans h′ (cong (λ b → Asking-again.leave i b (without-answers s′)) h) , f′
      second : Alike ((i , false) ∷ own) after after-old
      second q s₀ g = step {next = λ q s → New.along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q s (last s₀)} {old = λ q s → Old.along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q s (last-old (without-answers s₀))}
        (tree-same n ((i , true) ∷ own) ((i , true) ∷ ε) t′ (last s₀) (last-old (without-answers s₀)) (third s₀ g)) q _ _ (turn-same i true (without-answers st) s₀ g)

  same-run : (budget : Nat) (t : Tree A) → N.asked-once budget n₀ δ t u ≡ O.bounded budget n₀ δ t u
  same-run budget t = tree-same n₀ [] δ t (λ p _ → done p) (λ p _ → done p) (λ p st f → refl) exhausted (untouched budget) tt

------------------------------------------------------------------------
-- 4. So CA28M's theorems hold for it.

module _ {A B C : Set} (go : Going A B C) (budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  kept-within : total (Keeping.asked-once go budget n δ t u) ≤ budget
  kept-within = subst′ (sym (same-run go n δ u budget t)) (Asking-again.bounded-within go budget n δ t u)
    where
    subst′ : {x y : Stream (Event C)} → y ≡ x → total y ≤ budget → total x ≤ budget
    subst′ refl p = p

  kept-right : (W : Client A B C) → Gives go W → results (Keeping.asked-once go budget n δ t u) ≡ flat (over W n δ (pair t u))
  kept-right W gives-W = trans (cong results (same-run go n δ u budget t)) (Asking-again.bounded-right go W gives-W n δ u budget t)

module _ {A B : Set} (budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  kept-search : {C : Set} (more : A × B → Tree C) → decode (results (Keeping.asked-once (going-on more) budget n δ t u)) ≡ search n δ (pair t u >>=ᵀ more)
  kept-search more = trans (cong (λ s → decode (results s)) (same-run (going-on more) n δ u budget t)) (Asking-again.budget-decoded budget t u n δ more)

  kept-states : results (Keeping.asked-once tracing budget n δ t u) ≡ flat (on-answers (from-caller δ) (traced n δ (pair t u)))
  kept-states = trans (cong results (same-run tracing n δ u budget t)) (Asking-again.budget-states budget t u n δ)
