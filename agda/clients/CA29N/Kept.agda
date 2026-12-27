{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29N, CA28M's budgeted client with one question for each decision. On the way down it
-- asks whether the key is one of the second tree, and it keeps the answer with the decision. The
-- other side of the split, the way back and every record that is made read the answer there.
--
-- The answers have a type that depends on the way: one for each decision, no more and no less.
-- So nothing can be taken back that wasn't put down. The proofs are in KeptRight.
module CA29N.Kept where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Keys using (known)
open import CA13I.Replay using (Trace ; trace)
open import CA22J.Continue using (with-way)
open import CA23R.Serve using (Going ; module Engine)
open import CA24N.Reuse using (noted-down)
open import CA28M.Work
open import CA28M.Client using (Purchase ; the-keys ; a-record ; nothing-more ; Event ; gives ; spent ; Record ; if-known)
open import Agda.Builtin.Nat using (_-_)

------------------------------------------------------------------------
-- 1. The answers for the decisions of a way

Answers : Decisions → Set
Answers []        = ⊤
Answers (_ ∷ own) = Bool × Answers own

-- When the keys are found, the decisions so far are asked about once.
ask-all : List ID → (own : Decisions) → Answers own
ask-all ks []              = tt
ask-all ks ((i , _) ∷ own) = known i ks , ask-all ks own

-- The decisions on keys of the second tree, and the fuel that was left at the last of them. No key is compared.
noted-by : (own : Decisions) → Answers own → Decisions
noted-by []              _        = []
noted-by ((i , b) ∷ own) (c , cs) = noted-down c i b (noted-by own cs)

begun-by : (own : Decisions) → Answers own → Nat → Nat
begun-by []        _        n = n
begun-by (_ ∷ own) (c , cs) n = if-known c n (begun-by own cs (suc n))

------------------------------------------------------------------------
-- 2. What is known at a place of the first tree

data State (B : Set) (own : Decisions) : Set where
  untouched  : Nat → State B own
  one-served : Nat → State B own
  ready      : Tree B → List ID → Nat → Answers own → Maybe (Record B) → State B own
  used-up    : State B own

module _ {B : Set} {own : Decisions} where

  put-down : (i : ID) (b c : Bool) → Tree B → List ID → Nat → Answers own → Maybe (Record B) → State B ((i , b) ∷ own)
  put-down i b c v ks w cs r = ready v ks w (c , cs) (if-known c nothing r)

  -- Down, into the first side: the one question
  enter : (i : ID) (b : Bool) → State B own → State B ((i , b) ∷ own)
  enter i b (untouched w)       = untouched w
  enter i b (one-served w)      = one-served w
  enter i b (ready v ks w cs r) = put-down i b (known i ks) v ks w cs r
  enter i b used-up             = used-up

  -- From the first side into the other one. The keys may have been found in between.
  turn : (i : ID) {b : Bool} (b′ : Bool) → State B ((i , b) ∷ own) → State B ((i , b′) ∷ own)
  turn i b′ (untouched w)             = untouched w
  turn i b′ (one-served w)            = one-served w
  turn i b′ (ready v ks w (c , cs) r) = put-down i b′ c v ks w cs r
  turn i b′ used-up                   = used-up

  in-scope-of : State B own → Maybe (Record B)
  in-scope-of (ready _ _ _ _ r) = r
  in-scope-of _                 = nothing

  -- Back above the decision, where the state was `before` on the way down
  leave : {i : ID} {b : Bool} (before : State B own) → State B ((i , b) ∷ own) → State B own
  leave before (untouched w)             = untouched w
  leave before (one-served w)            = one-served w
  leave before (ready v ks w (c , cs) r) = ready v ks w cs (if-known c (in-scope-of before) r)
  leave before used-up                   = used-up

------------------------------------------------------------------------
-- 3. The client. Apart from the state it is CA28M's.

module Keeping {A B C : Set} (go : Going A B C) where
  open Engine go using (afresh ; listed)

  Next-at : Decisions → Set
  Next-at own = Status → State B own → Stream (Event C)

  relay : Stream C → Status → (Status → Stream (Event C)) → Stream (Event C)
  relay (yield c s) p next = yield (gives c) (relay s p next)
  relay (done q)    p next = next (both p q)

  module Run (n₀ : Nat) (δ : Decisions) (u : Tree B) where

    module _ (own : Decisions) (next : Next-at own) where

      ordinarily : Trace A → State B own → Status → Stream (Event C)
      ordinarily x st p = relay (afresh δ u x exhausted done) p (λ q → next q st)

      from-record : Tree B → List ID → Nat → Answers own → Record B → Trace A → Status → Stream (Event C)
      from-record v ks w cs r x p = relay (listed δ r x exhausted done) p (λ q → next q (ready v ks w cs (just r)))

      bought-record : (v : Tree B) (ks : List ID) (w : Nat) → Answers own → Trace A → Status → Paid (Record B) → Stream (Event C)
      bought-record v ks w cs x p (just (r , left)) = yield (spent a-record (w - left)) (from-record v ks left cs r x p)
      bought-record v ks w cs x p nothing           = yield (spent nothing-more w) (ordinarily x used-up p)

      make-record : (v : Tree B) (ks : List ID) (w : Nat) → Answers own → Trace A → Status → Stream (Event C)
      make-record v ks w cs x p = bought-record v ks w cs x p (gather-within with-way w (begun-by own cs (Trace.spare x)) 0 [] (noted-by own cs ++ δ) v)

      bought-keys : Nat → Trace A → Status → Paid (Tree B × List ID) → Stream (Event C)
      bought-keys w x p (just ((v , ks) , left)) = yield (spent the-keys (w - left)) (make-record v ks left (ask-all ks own) x p)
      bought-keys w x p nothing                  = yield (spent nothing-more w) (ordinarily x used-up p)

      serve : Trace A → Status → State B own → Stream (Event C)
      serve x p (untouched w)              = ordinarily x (one-served w) p
      serve x p (one-served w)             = bought-keys w x p (survey w n₀ δ u [])
      serve x p (ready v ks w cs nothing)  = make-record v ks w cs x p
      serve x p (ready v ks w cs (just r)) = from-record v ks w cs r x p
      serve x p used-up                    = ordinarily x used-up p

    along-tree  : Nat → (own ε : Decisions) → Tree A → Status → State B own → Next-at own → Stream (Event C)
    along-treeC : Maybe Bool → Nat → (own ε : Decisions) → ID → Tree A → Tree A → Status → State B own → Next-at own → Stream (Event C)
    along-tree n own ε (ret a)         p st next = serve own next (trace a own n) p st
    along-tree n own ε (choice i t t′) p st next = along-treeC (decided i ε) n own ε i t t′ p st next
    along-tree n own ε fail            p st next = next p st
    along-treeC (just false) n       own ε i t t′ p st next = along-tree n own ε t p st next
    along-treeC (just true)  n       own ε i t t′ p st next = along-tree n own ε t′ p st next
    along-treeC nothing      zero    own ε i t t′ p st next = next cut st
    along-treeC nothing      (suc n) own ε i t t′ p st next =
      along-tree n ((i , false) ∷ own) ((i , false) ∷ ε) t p (enter i false st) λ q s →
      along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q (turn i true s) λ q′ s′ → next q′ (leave (leave st s) s′)

  asked-once : Nat → Nat → Decisions → Tree A → Tree B → Stream (Event C)
  asked-once budget n δ t u = Run.along-tree n δ u n [] δ t exhausted (untouched budget) λ p _ → done p
